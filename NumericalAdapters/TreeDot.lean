import NumericalAdapters.Reduction
import NumericalAdapters.Providers

/-! A rounded product at each leaf and a rounded addition at each internal node.
Indices follow the given tree, including repeated leaves and explicit zero padding. -/
noncomputable section
namespace NumericalAdapters.TreeDot
open FP Providers Profiles

variable {A : Type} {decode : A → Option ℝ} (add mul : Binary decode)

def execute (zero : A) (t : ReductionTree) (a b : ℕ → A) : A :=
  t.eval zero (fun l r => add.run (l,r)) (fun i => mul.run (a i,b i))

def products (x y : ℕ → ℝ) (i : ℕ) : ℝ := mul.model (x i,y i)

def guards (t : ReductionTree) (x y : ℕ → ℝ) : Prop :=
  (∀ i ∈ t.leaves, mul.guard (x i,y i)) ∧
  Reduction.Guards (fun l r => add.model (l,r)) (fun l r => add.guard (l,r))
    0 (products mul x y) t

theorem transfer {zero : A} (hz : decode zero = some 0)
    (t : ReductionTree) {a b : ℕ → A} {x y : ℕ → ℝ}
    (hx : ∀ i ∈ t.leaves, decode (a i) = some (x i))
    (hy : ∀ i ∈ t.leaves, decode (b i) = some (y i))
    (hg : guards add mul t x y) :
    decode (execute add mul zero t a b) =
      some (t.eval 0 (fun l r => add.model (l,r)) (products mul x y)) := by
  induction t with
  | zero => exact hz
  | input i =>
    have h : i ∈ (ReductionTree.input i).leaves := by simp [ReductionTree.leaves]
    exact mul.realizes _ _ ⟨hx i h, hy i h⟩ (hg.1 i h)
  | add l r hl hr =>
    have left := hl (fun i h => hx i (List.mem_append_left _ h))
      (fun i h => hy i (List.mem_append_left _ h))
      ⟨fun i h => hg.1 i (List.mem_append_left _ h), hg.2.1⟩
    have right := hr (fun i h => hx i (List.mem_append_right _ h))
      (fun i h => hy i (List.mem_append_right _ h))
      ⟨fun i h => hg.1 i (List.mem_append_right _ h), hg.2.2.1⟩
    exact add.realizes _ _ ⟨left,right⟩ hg.2.2.2

theorem exact_sum (t : ReductionTree) (z : ℕ → ℝ) :
    t.eval 0 (· + ·) z = (t.leaves.map z).sum := by
  induction t <;> simp_all [ReductionTree.eval, ReductionTree.leaves]

/-- Each local budget is evaluated at the actual operands. The target counts
each product occurrence, without imposing associativity on stored addition. -/
theorem mixed {u e v f : ℝ}
    (ha : MixedProfile Spec.add add.model add.guard (fun _ => u) (fun _ => e))
    (hm : MixedProfile Spec.mul mul.model mul.guard (fun _ => v) (fun _ => f))
    {zero : A} (hz : decode zero = some 0)
    (t : ReductionTree) {a b : ℕ → A} {x y : ℕ → ℝ}
    (hx : ∀ i ∈ t.leaves, decode (a i) = some (x i))
    (hy : ∀ i ∈ t.leaves, decode (b i) = some (y i))
    (hg : guards add mul t x y) :
    ∃ z, decode (execute add mul zero t a b) = some z ∧
      |z - (t.leaves.map (fun i => x i * y i)).sum| ≤
        Reduction.budget (fun l r => add.model (l,r)) (fun l r => u * |l+r| + e)
          (fun i => v * |x i * y i| + f) (products mul x y) t := by
  refine ⟨_, transfer add mul hz t hx hy hg, ?_⟩
  rw [← exact_sum]
  exact Reduction.local_error_on_leaves _ (fun l r => add.guard (l,r)) _ _ _ _
    (fun l r h => ha.bound (l,r) h) t (fun i h => hm.bound _ (hg.1 i h)) hg.2

end NumericalAdapters.TreeDot
