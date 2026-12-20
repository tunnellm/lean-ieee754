import NumericalAdapters.Selection
import NumericalAdapters.Representation

namespace NumericalAdapters.Selection.Tests
open scoped Classical
noncomputable section

private theorem guards {ι : Type*} (keep : ι → ι → Option Bool) (xs : List ι) :
    Guards keep (fun _ _ => True) xs := by
  have aux (s : Outcome ι) : FoldGuards (step keep) (siteGuard (fun _ _ => True)) s xs := by
    induction xs generalizing s with
    | nil => trivial
    | cons i xs ih => exact ⟨by cases s <;> trivial,ih _⟩
  exact aux .empty

-- A represented finite-vector consumer, with comparison agreement as a local
-- decision-provider obligation, rather than assuming the final selected index.
theorem vector_transfer {n : ℕ} {W : Type*} {rep : W → ℝ → Prop}
    (words : Fin n → W) (values : Fin n → ℝ) (hrep : ∀ i, rep (words i) (values i))
    (compare : W × W → Option Bool)
    (hc : Decisions.On (fun (w : W × W) (v : ℝ × ℝ) => rep w.1 v.1 ∧ rep w.2 v.2) compare
      (fun v => ¬v.1 < v.2) (fun _ => True)) :
    select (fun i j => compare (words i,words j)) (List.finRange n) =
      lift ((List.finRange n).argmax values) := by
  calc
    _ = select (scorePolicy values) (List.finRange n) :=
      by
        apply transfer (guard := fun _ _ => True) _ _ (guards _ _)
        intro i j _
        rw [hc.value (words i,words j) (values i,values j) ⟨hrep i,hrep j⟩ trivial]
        by_cases hp : values i < values j <;> simp [scorePolicy,hp]
    _ = _ := score_select _ _

-- A second consumer chooses the least-index absolute diagonal maximizer.
-- It does not silently substitute VALUE selection for absolute selection.
theorem pivot_scores {n : ℕ} (A : Fin n → Fin n → ℝ) (m : Fin n)
    (maximal : ∀ i, |A i i| ≤ |A m m|)
    (first : ∀ i, |A m m| ≤ |A i i| → m.val ≤ i.val) :
    select (scorePolicy (fun i => |A i i|)) (List.finRange n) = .selected m :=
  (finite_selected_iff _ m).mpr ⟨maximal,first⟩

example : select (scorePolicy (fun _ : Fin 0 => (0:ℝ))) [] = .empty := rfl

example : select (scorePolicy ![(-3:ℝ),-1,-1]) (List.finRange 3) = .selected 1 := by
  apply (finite_selected_iff _ _).mpr
  constructor
  · intro i; fin_cases i <;> norm_num
  · intro i hi; fin_cases i <;> norm_num at *

example : select (scorePolicy ![(-3:ℝ),-1,-1]) (List.finRange 3) ≠ .selected 2 := by
  intro he
  have h := (finite_selected_iff ![(-3:ℝ),-1,-1] (2 : Fin 3)).mp he
  have wrong := h.2 (1 : Fin 3) (by change (-1:ℝ) ≤ -1; rfl)
  norm_num at wrong

example : select (scorePolicy (fun i : Fin 3 => |(![(-3:ℝ),-1,-1]) i|))
    (List.finRange 3) = .selected 0 := by
  apply (finite_selected_iff _ _).mpr
  constructor
  · intro i; fin_cases i <;> norm_num
  · intro i _; exact Nat.zero_le _

-- The first comparison is unordered. The later comparison is not required,
-- and empty and unordered are distinguishable outcomes.
example : select (fun _ _ : Fin 3 => none) (List.finRange 3) = .unordered := rfl
example : select (fun _ _ : Fin 0 => none) [] ≠ .unordered := by decide +kernel

-- A computable tagged storage example: equal real zeros keep the first word,
-- including its sign metadata. Sign-bit selection is a DIFFERENT supplied policy.
private def zeros : Fin 2 → ℤ × Bool := ![(0,true),(0,false)]
private def valueKeep (a b : ℤ × Bool) : Option Bool := some (decide (a.1 ≥ b.1))
private def signKeep (a b : ℤ × Bool) : Option Bool := some (!a.2 || b.2)

example : select (fun i j => valueKeep (zeros i) (zeros j)) (List.finRange 2) = .selected 0 ∧
    (zeros 0).2 = true := by decide +kernel
example : select (fun i j => signKeep (zeros i) (zeros j)) (List.finRange 2) = .selected 1 ∧
    (zeros 1).2 = false := by decide +kernel

-- A semantic state may retain both magnitude and zero-sign metadata. The local
-- comparison contract must then respect that full representation.
example {n : ℕ} {W V : Type*} {rep : W → V → Prop}
    (words : Fin n → W) (values : Fin n → V) (hr : ∀ i, rep (words i) (values i))
    (run : W × W → Option Bool) (model : V × V → Option Bool)
    (hc : Schedule.RefinesOn (fun w v => rep w.1 v.1 ∧ rep w.2 v.2) Eq run model (fun _ => True)) :
    select (fun i j => run (words i,words j)) (List.finRange n) =
      select (fun i j => model (values i,values j)) (List.finRange n) :=
  represented_transfer hc words values hr _ (guards _ _)

end
end NumericalAdapters.Selection.Tests

/-- info: 'NumericalAdapters.Selection.transfer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Selection.transfer

/-- info: 'NumericalAdapters.Selection.represented_transfer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Selection.represented_transfer

/-- info: 'NumericalAdapters.Selection.score_select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Selection.score_select

/-- info: 'NumericalAdapters.Selection.finite_selected_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Selection.finite_selected_iff

/-- info: 'NumericalAdapters.Selection.score_empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Selection.score_empty_iff

/-- info: 'NumericalAdapters.Selection.comparison_of_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Selection.comparison_of_decision

noncomputable section
namespace NumericalAdapters.Selection.Tests
open scoped Classical

/-- An independent vector-domain consumer: storage may be arbitrary, provided
its comparison provider represents real order on the supplied values. -/
theorem coordinate_bounds {W : Type*} (decode : W → Option ℝ) (le : W → W → Bool)
    (comparison : ∀ a b x y,decode a=some x → decode b=some y → le a b=decide (x≤y))
    (n : ℕ) (low value high : Fin n → W) (lower x upper : Fin n → ℝ)
    (hl : FunctionRep decode low lower) (hx : FunctionRep decode value x) (hu : FunctionRep decode high upper) :
    Decisions.allFin n (fun i => le (low i) (value i) && le (value i) (high i))=
      decide (∀ i,lower i≤x i ∧ x i≤upper i) := by
  apply Decisions.allFin_eq_decide
  intro i
  rw [comparison _ _ _ _ (hl i) (hx i),comparison _ _ _ _ (hx i) (hu i)]
  by_cases hleft : lower i≤x i <;> by_cases hright : x i≤upper i <;> simp [hleft,hright]

theorem empty_bounds (test : Fin 0 → Bool) : Decisions.allFin 0 test=true := rfl
end NumericalAdapters.Selection.Tests
/-- info: 'NumericalAdapters.Decisions.allFin_eq_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Decisions.allFin_eq_decide
/-- info: 'NumericalAdapters.Selection.Tests.coordinate_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Selection.Tests.coordinate_bounds
/-- info: 'NumericalAdapters.Selection.Tests.empty_bounds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Selection.Tests.empty_bounds
