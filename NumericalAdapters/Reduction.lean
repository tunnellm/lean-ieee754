import NumericalAdapters.SequentialDot
import NumericalAdapters.ReductionTreeBase
import NumericalAdapters.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer and local budgets for the existing FP reduction syntax. These
rules preserve child order and count only operations in the supplied tree.
A budget may include a relative term, an underflow allowance, or a half-ULP. -/
namespace NumericalAdapters.Reduction
open FP
universe u v

def Guards {α : Type} (add : α → α → α) (guard : α → α → Prop)
    (zero : α) (x : ℕ → α) : ReductionTree → Prop
  | .zero | .input _ => True
  | .add l r => Guards add guard zero x l ∧ Guards add guard zero x r ∧
      guard (l.eval zero add x) (r.eval zero add x)

theorem eval_transfer {α σ : Type} {rep : α → σ → Prop}
    {run : α → α → α} {add : σ → σ → σ} {guard : σ → σ → Prop}
    (hr : ∀ a b x y, rep a x → rep b y → guard x y → rep (run a b) (add x y))
    {zeroA : α} {zeroS : σ} (hz : rep zeroA zeroS)
    {a : ℕ → α} {x : ℕ → σ} (hi : ∀ i, rep (a i) (x i))
    (t : ReductionTree) (hg : Guards add guard zeroS x t) :
    rep (t.eval zeroA run a) (t.eval zeroS add x) := by
  induction t with
  | zero => exact hz
  | input i => exact hi i
  | add l r hl hr' => exact hr _ _ _ _ (hl hg.1) (hr' hg.2.1) hg.2.2

/-- The exact same leaf occurrences and internal additions, with new indices. -/
def reindex (f : ℕ → ℕ) : ReductionTree → ReductionTree
  | .zero => .zero
  | .input i => .input (f i)
  | .add l r => .add (reindex f l) (reindex f r)

theorem eval_reindex {α : Type} (t : ReductionTree) (f : ℕ → ℕ)
    (zero : α) (add : α → α → α) (x : ℕ → α) :
    (reindex f t).eval zero add x = t.eval zero add (x ∘ f) := by
  induction t with
  | zero => rfl
  | input i => rfl
  | add l r hl hr => simp [reindex, ReductionTree.eval, hl, hr]

theorem leaves_reindex (t : ReductionTree) (f : ℕ → ℕ) :
    (reindex f t).leaves = t.leaves.map f := by
  induction t with
  | zero => rfl
  | input i => rfl
  | add l r hl hr => simp [reindex, ReductionTree.leaves, hl, hr]

/-- Leaf allowances and site allowances remain separate in the recursion.
Every site budget is evaluated at the computed, rather than exact, children. -/
noncomputable def budget (add : ℝ → ℝ → ℝ) (site : ℝ → ℝ → ℝ)
    (leaf : ℕ → ℝ) (x : ℕ → ℝ) : ReductionTree → ℝ
  | .zero => 0
  | .input i => leaf i
  | .add l r => budget add site leaf x l + budget add site leaf x r +
      site (l.eval 0 add x) (r.eval 0 add x)

theorem local_error_on_leaves (add : ℝ → ℝ → ℝ) (guard : ℝ → ℝ → Prop)
    (site : ℝ → ℝ → ℝ) (leaf x exact : ℕ → ℝ)
    (hs : ∀ a b, guard a b → |add a b - (a + b)| ≤ site a b)
    (t : ReductionTree) (hi : ∀ i ∈ t.leaves, |x i - exact i| ≤ leaf i)
    (hg : Guards add guard 0 x t) :
    |t.eval 0 add x - t.eval 0 (· + ·) exact| ≤ budget add site leaf x t := by
  induction t with
  | zero => simp [ReductionTree.eval, budget]
  | input i => exact hi i (by simp [ReductionTree.leaves])
  | add l r hl hr =>
      have hsite := hs _ _ hg.2.2
      have he :
          (ReductionTree.add l r).eval 0 add x -
            (ReductionTree.add l r).eval 0 (· + ·) exact =
          (add (l.eval 0 add x) (r.eval 0 add x) -
              (l.eval 0 add x + r.eval 0 add x)) +
            ((l.eval 0 add x - l.eval 0 (· + ·) exact) +
              (r.eval 0 add x - r.eval 0 (· + ·) exact)) := by
        simp only [ReductionTree.eval]
        ring
      rw [he]
      have htri := abs_add_le
        (add (l.eval 0 add x) (r.eval 0 add x) -
          (l.eval 0 add x + r.eval 0 add x))
        ((l.eval 0 add x - l.eval 0 (· + ·) exact) +
          (r.eval 0 add x - r.eval 0 (· + ·) exact))
      have hchildren := abs_add_le
        (l.eval 0 add x - l.eval 0 (· + ·) exact)
        (r.eval 0 add x - r.eval 0 (· + ·) exact)
      simp only [budget]
      have left := hl (fun i h => hi i (List.mem_append_left _ h)) hg.1
      have right := hr (fun i h => hi i (List.mem_append_right _ h)) hg.2.1
      linarith

theorem local_error (add : ℝ → ℝ → ℝ) (guard : ℝ → ℝ → Prop)
    (site : ℝ → ℝ → ℝ) (leaf x exact : ℕ → ℝ)
    (hs : ∀ a b, guard a b → |add a b - (a + b)| ≤ site a b)
    (hi : ∀ i, |x i - exact i| ≤ leaf i)
    (t : ReductionTree) (hg : Guards add guard 0 x t) :
    |t.eval 0 add x - t.eval 0 (· + ·) exact| ≤ budget add site leaf x t :=
  local_error_on_leaves add guard site leaf x exact hs t (fun i _ => hi i) hg

/-- A singleton start avoids an implicit call to add zero. -/
def firstFold {α : Type*} (add : α → α → α) (zero : α) : List α → α
  | [] => zero
  | x :: xs => xs.foldl add x

theorem firstFold_eq_zeroFold {α : Type*} (add : α → α → α) (zero : α)
    (hz : ∀ x, add zero x = x) (xs : List α) :
    firstFold add zero xs = xs.foldl add zero := by
  cases xs with
  | nil => rfl
  | cons x xs => simp [firstFold, hz]

/-- Reuse the ordered fold rule for an already selected input permutation.
Choosing that permutation by comparisons is a separate decision contract. -/
theorem ordered_fold_transfer {α σ : Type*} {rep : α → σ → Prop}
    {run : α → α → α} {add : σ → σ → σ} {guard : σ → σ → Prop}
    (hr : ∀ a b x y, rep a x → rep b y → guard x y → rep (run a b) (add x y))
    {cs : List α} {xs : List σ} (hi : List.Forall₂ rep cs xs)
    {a : α} {x : σ} (ha : rep a x) (hg : FoldGuards add guard x xs) :
    rep (cs.foldl run a) (xs.foldl add x) :=
  foldl_transfer (fun a x b y ha hb hg => hr a b x y ha hb hg) hi ha hg

end NumericalAdapters.Reduction
