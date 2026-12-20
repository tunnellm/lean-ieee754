import NumericalAdapters.Schedule
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.FinRange

/-! Ordered selection over finite candidates. A supplied comparison says whether
to keep the incumbent. `none` is an absorbing unordered exit; an empty candidate
list is a different result. Representation transfer preserves the exact index,
including the supplied tie policy, rather than merely a maximal value. -/
namespace NumericalAdapters.Selection
open scoped Classical

inductive Outcome (ι : Type*) where
  | empty
  | selected (index : ι)
  | unordered
  deriving DecidableEq

def step {ι : Type*} (keep : ι → ι → Option Bool) : Outcome ι → ι → Outcome ι
  | .empty, j => .selected j
  | .unordered, _ => .unordered
  | .selected i, j => match keep i j with
    | none => .unordered
    | some true => .selected i
    | some false => .selected j

def select {ι : Type*} (keep : ι → ι → Option Bool) (xs : List ι) : Outcome ι :=
  xs.foldl (step keep) .empty

def siteGuard {ι : Type*} (guard : ι → ι → Prop) : Outcome ι → ι → Prop
  | .selected i, j => guard i j
  | _, _ => True

def Guards {ι : Type*} (keep : ι → ι → Option Bool) (guard : ι → ι → Prop)
    (xs : List ι) : Prop := FoldGuards (step keep) (siteGuard guard) .empty xs

/-- Only comparisons actually visited require agreement; no comparison is
issued for the first element or after an unordered exit. -/
theorem transfer {ι : Type*} {run model : ι → ι → Option Bool} {guard : ι → ι → Prop}
    (agreement : ∀ i j, guard i j → run i j = model i j) (xs : List ι)
    (hg : Guards model guard xs) : select run xs = select model xs := by
  have localStep : ∀ (a s : Outcome ι) (i j : ι), a = s → i = j → siteGuard guard s j →
      step run a i = step model s j := by
    intro a s i j hs hj hg
    subst a; subst i
    cases s with
    | empty => rfl
    | unordered => rfl
    | selected k => simp only [step,agreement k j hg]
  have inputs : List.Forall₂ Eq xs xs := by
    clear hg
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons rfl ih
  exact foldl_transfer localStep inputs rfl hg

/-- Stored scores and semantic scores can use any representation, including
signed-zero metadata. Comparison agreement is a local provider premise. -/
theorem represented_transfer {ι W V : Type*} {rep : W → V → Prop}
    {run : W × W → Option Bool} {model : V × V → Option Bool} {guard : V × V → Prop}
    (comparison : Schedule.RefinesOn (fun w v => rep w.1 v.1 ∧ rep w.2 v.2)
      Eq run model guard) (words : ι → W) (values : ι → V) (hrep : ∀ i, rep (words i) (values i))
    (xs : List ι)
    (hg : Guards (fun i j => model (values i,values j))
      (fun i j => guard (values i,values j)) xs) :
    select (fun i j => run (words i,words j)) xs =
      select (fun i j => model (values i,values j)) xs :=
  transfer (fun i j hg => comparison _ _ ⟨hrep i,hrep j⟩ hg) xs hg

/-- A total Boolean decision provider is one way to supply comparison agreement.
For unordered comparisons use `represented_transfer` directly. -/
theorem comparison_of_decision {W V : Type*} {rep : W → V → Prop}
    {run : W × W → Option Bool} {predicate guard : V × V → Prop}
    (h : Decisions.On (fun w v => rep w.1 v.1 ∧ rep w.2 v.2) run predicate guard) :
    Schedule.RefinesOn (fun w v => rep w.1 v.1 ∧ rep w.2 v.2) Eq run
      (fun v => some (decide (predicate v))) guard := h.value

noncomputable section
open scoped Classical

/-- Strict improvement replaces the incumbent; equal scores keep the first.
Use `fun i => |score i|` explicitly when absolute-value selection is intended. -/
def scorePolicy {ι : Type*} (score : ι → ℝ) (i j : ι) : Option Bool :=
  some (decide (¬score i < score j))

def lift {ι : Type*} : Option ι → Outcome ι
  | none => .empty
  | some i => .selected i

theorem score_step {ι : Type*} (score : ι → ℝ) (s : Option ι) (j : ι) :
    step (scorePolicy score) (lift s) j =
      lift (List.argAux (fun b c => score c < score b) s j) := by
  cases s with
  | none => rfl
  | some i =>
    by_cases h : score i < score j <;> simp [step,scorePolicy,lift,List.argAux,h]

theorem score_fold {ι : Type*} (score : ι → ℝ) (xs : List ι) (s : Option ι) :
    xs.foldl (step (scorePolicy score)) (lift s) =
      lift (xs.foldl (List.argAux (fun b c => score c < score b)) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons j xs ih => simp only [List.foldl_cons,score_step,ih]

/-- Reuse mathlib's first-maximizer specification instead of reproving argmax. -/
theorem score_select {ι : Type*} (score : ι → ℝ) (xs : List ι) :
    select (scorePolicy score) xs = lift (xs.argmax score) := score_fold score xs none

theorem selected_iff {ι : Type*} [DecidableEq ι] (score : ι → ℝ) (xs : List ι) (m : ι) :
    select (scorePolicy score) xs = .selected m ↔
      m ∈ xs ∧ (∀ a ∈ xs, score a ≤ score m) ∧
        ∀ a ∈ xs, score m ≤ score a → xs.idxOf m ≤ xs.idxOf a := by
  rw [score_select]
  have same : lift (xs.argmax score) = Outcome.selected m ↔ xs.argmax score = some m := by
    cases xs.argmax score <;> simp [lift]
  exact same.trans List.argmax_eq_some_iff

/-- On ascending finite indices the first maximal score is the least index. -/
theorem finite_selected_iff {n : ℕ} (score : Fin n → ℝ) (m : Fin n) :
    select (scorePolicy score) (List.finRange n) = .selected m ↔
      (∀ a, score a ≤ score m) ∧ (∀ a, score m ≤ score a → m.val ≤ a.val) := by
  simpa only [List.mem_finRange,true_and,forall_const,List.idxOf_finRange] using
    selected_iff score (List.finRange n) m

theorem score_empty_iff {ι : Type*} (score : ι → ℝ) (xs : List ι) :
    select (scorePolicy score) xs = .empty ↔ xs = [] := by
  rw [score_select]
  have same : lift (xs.argmax score) = Outcome.empty ↔ xs.argmax score = none := by
    cases xs.argmax score <;> simp [lift]
  exact same.trans List.argmax_eq_none

end
end NumericalAdapters.Selection
