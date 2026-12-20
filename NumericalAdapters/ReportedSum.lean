import NumericalAdapters.ReportedSchedule
import NumericalAdapters.TreeDot

/-! Raw sums with a left-before-right reduction tree. A zero node copies the
supplied zero word, and a leaf copies its input word. Each internal node
executes the selected addition, including nodes with explicit padding. -/

namespace NumericalAdapters.ReportedSchedule
open FP

variable {ι W : Type*}

/-- Evaluate a reduction tree with a report at each visited operation. -/
def tree (zero : W) (input : ℕ → ReportedSchedule ι W)
    (add : W → W → ReportedSchedule ι W) : ReductionTree → ReportedSchedule ι W
  | .zero => pure zero
  | .input i => input i
  | .add l r => (tree zero input add l).bind fun x =>
      (tree zero input add r).bind fun y => add x y

theorem tree_log (zero : W) (input : ℕ → ReportedSchedule ι W)
    (add : W → W → ReportedSchedule ι W) (t : ReductionTree) :
    (tree zero input add t).log =
      Logged.tree (Logged.pure zero) (fun i => (input i).log) (fun x y => (add x y).log) t := by
  induction t with
  | zero => rfl
  | input i => rfl
  | add l r hl hr =>
    simp only [tree, bind, Logged.tree, hl, hr]
    rfl

theorem tree_word {A : Type} (zero : A) (input : ℕ → ReportedSchedule ι A)
    (add : A → A → ReportedSchedule ι A) (t : ReductionTree) :
    (tree zero input add t).log.value =
      t.eval zero (fun x y => (add x y).log.value) (fun i => (input i).log.value) := by
  induction t with
  | zero => rfl
  | input i => rfl
  | add l r hl hr =>
    change (add (tree zero input add l).log.value (tree zero input add r).log.value).log.value = _
    rw [hl, hr]
    rfl

/-- Site labels in the order of execution, with repeated labels retained. -/
def treeSites (input : ℕ → List ι) (addition : List ι) : ReductionTree → List ι
  | .zero => []
  | .input i => input i
  | .add l r => treeSites input addition l ++ treeSites input addition r ++ addition

theorem tree_order (zero : W) (input : ℕ → ReportedSchedule ι W)
    (add : W → W → ReportedSchedule ι W) (inputs : ℕ → List ι) (addition : List ι)
    (hi : ∀ i, (input i).log.sites.map FlagEvent.site = inputs i)
    (ha : ∀ x y, (add x y).log.sites.map FlagEvent.site = addition) (t : ReductionTree) :
    (tree zero input add t).log.sites.map FlagEvent.site = treeSites inputs addition t := by
  induction t with
  | zero => rfl
  | input i => exact hi i
  | add l r hl hr =>
    simp [tree, bind, Logged.bind, SiteComposition.Recorded.andThen, treeSites,
      hl, hr, ha, List.append_assoc]

end NumericalAdapters.ReportedSchedule

namespace NumericalAdapters.ReportedSum
open FP Providers Profiles

variable {W : Type} {P : Type*} {decode : W → Option ℝ} {spec : SiteSpec (W × W) W}
    (add : { op : ReportedOp (W × W) W P decode // op.Refines spec })

def tree (zero : W) (a : ℕ → W) (t : ReductionTree) : ReportedSchedule Unit W :=
  ReportedSchedule.tree zero (fun i => .pure (a i)) (fun l r => .emit () add (l,r)) t

/-- Left-associated sum of consecutive inputs. Nonempty sums start at the
first input, so a singleton incurs no addition and preserves its raw word. -/
def sequentialShape (start : ℕ) : ℕ → ReductionTree
  | 0 => .zero
  | 1 => .input start
  | n + 2 => .add (sequentialShape start (n + 1)) (.input (start + n + 1))

def sequential (zero : W) (a : ℕ → W) (start n : ℕ) : ReportedSchedule Unit W :=
  tree add zero a (sequentialShape start n)

theorem tree_log (zero : W) (a : ℕ → W) (t : ReductionTree) :
    (tree add zero a t).log =
      Logged.tree (Logged.pure zero) (fun i => Logged.pure (a i))
        (fun l r => add.val.record () (l,r)) t :=
  ReportedSchedule.tree_log _ _ _ _

theorem tree_word (zero : W) (a : ℕ → W) (t : ReductionTree) :
    (tree add zero a t).log.value = t.eval zero (fun l r => (add.val.run (l,r)).1) a :=
  ReportedSchedule.tree_word _ _ _ _

theorem sequential_word (zero : W) (a : ℕ → W) (start n : ℕ) :
    (sequential add zero a start n).log.value =
      (sequentialShape start n).eval zero (fun l r => (add.val.run (l,r)).1) a :=
  tree_word add zero a _

theorem tree_order (zero : W) (a : ℕ → W) (t : ReductionTree) :
    (tree add zero a t).log.sites.map FlagEvent.site = List.replicate t.additions () := by
  unfold tree
  rw [ReportedSchedule.tree_order _ _ _ (fun _ => []) [()] (fun _ => rfl) (fun _ _ => rfl)]
  induction t with
  | zero => rfl
  | input i => rfl
  | add l r hl hr =>
    simp only [ReportedSchedule.treeSites, hl, hr, ReductionTree.additions,
      List.replicate_add, List.replicate_one]

theorem sequential_order (zero : W) (a : ℕ → W) (start n : ℕ) :
    (sequential add zero a start n).log.sites.map FlagEvent.site = List.replicate (n - 1) () := by
  rw [sequential, tree_order]
  congr 1
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n _ ih =>
    simp only [sequentialShape, ReductionTree.additions, ih, Nat.add_sub_cancel]
    omega

variable (p : add.val.Profile (PairRep decode))
    {zero : W} {a : ℕ → W} {x : ℕ → ℝ} {u eta : ℝ}

theorem tree_bound (t : ReductionTree) (initial : FlagSet)
    (hz : decode zero = some 0) (hx : ∀ i ∈ t.leaves, decode (a i) = some (x i))
    (he : MixedProfile Spec.add p.model p.guard (fun _ => u) (fun _ => eta))
    (hg : Reduction.Guards (Function.curry p.model) (Function.curry p.guard) 0 x t) :
    let run := tree add zero a t
    let r := Logged.observe run.log add.val.reader initial
    Reports r.flags (fun e => initial e = true ∨ ∃ i ∈ run.expected, i.2 e) ∧
    ∃ z, r.finiteOnly = some z ∧
      |z - (t.leaves.map x).sum| ≤ Reduction.budget (Function.curry p.model)
        (fun l r => u * |l+r| + eta) (fun _ => 0) x t := by
  refine ⟨ReportedSchedule.finish _ _ _, t.eval 0 (Function.curry p.model) x, ?_, ?_⟩
  · rw [Logged.observe_finite, tree_word]
    induction t with
    | zero => exact hz
    | input i => exact hx i (by simp [ReductionTree.leaves])
    | add l r hl hr =>
      exact p.realizes _ _ ⟨hl (fun i h => hx i (List.mem_append_left _ h)) hg.1,
        hr (fun i h => hx i (List.mem_append_right _ h)) hg.2.1⟩ hg.2.2
  · rw [← TreeDot.exact_sum]
    exact Reduction.local_error_on_leaves _ (Function.curry p.guard) _ _ _ _
      (fun l r h => he.bound (l,r) h) t (by simp) hg

theorem sequential_leaves (start n : ℕ) : (sequentialShape start n).leaves = List.range' start n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [sequentialShape, ReductionTree.leaves]
  | more n _ ih =>
    simp only [sequentialShape, ReductionTree.leaves, ih]
    simpa [List.range'_succ, Nat.add_assoc] using @List.range'_append start (n + 1) 1 1

theorem sequential_bound (start n : ℕ) (initial : FlagSet)
    (hz : decode zero = some 0) (hx : ∀ i ∈ List.range' start n, decode (a i) = some (x i))
    (he : MixedProfile Spec.add p.model p.guard (fun _ => u) (fun _ => eta))
    (hg : Reduction.Guards (Function.curry p.model) (Function.curry p.guard) 0 x
      (sequentialShape start n)) :
    let run := sequential add zero a start n
    let r := Logged.observe run.log add.val.reader initial
    Reports r.flags (fun e => initial e = true ∨ ∃ i ∈ run.expected, i.2 e) ∧
    ∃ z, r.finiteOnly = some z ∧
      |z - ((List.range' start n).map x).sum| ≤ Reduction.budget (Function.curry p.model)
        (fun l r => u * |l+r| + eta) (fun _ => 0) x (sequentialShape start n) := by
  simpa only [sequential, sequential_leaves] using
    tree_bound add p (sequentialShape start n) initial hz
      (fun i h => hx i (by simpa only [sequential_leaves] using h)) he hg

end NumericalAdapters.ReportedSum
