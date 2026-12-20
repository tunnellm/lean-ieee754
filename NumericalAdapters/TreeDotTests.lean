import NumericalAdapters.TreeDot

noncomputable section
namespace NumericalAdapters.TreeDotTests
open FP Providers TreeDot

-- Only the value at index 7 must decode. Both products are charged.
example {F : Type} {d : F → Option ℝ} (plus times : Binary d)
    {zero : F} (hz : d zero = some 0)
    (a b : ℕ → F) (x y : ℕ → ℝ)
    (ha : d (a 7) = some (x 7)) (hb : d (b 7) = some (y 7))
    (hm : times.guard (x 7, y 7))
    (hp : plus.guard (times.model (x 7, y 7), times.model (x 7, y 7))) :
    d (execute plus times zero (.add (.input 7) (.input 7)) a b) =
      some (plus.model (times.model (x 7, y 7), times.model (x 7, y 7))) := by
  apply transfer plus times hz (.add (.input 7) (.input 7)) (x := x) (y := y)
  · simpa [ReductionTree.leaves] using ha
  · simpa [ReductionTree.leaves] using hb
  · exact ⟨by simpa [ReductionTree.leaves] using hm, trivial, trivial, hp⟩

example {F : Type} {d : F → Option ℝ} (plus times : Binary d)
    (zero : F) (a b : ℕ → F) : execute plus times zero .zero a b = zero := rfl

example (add : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (e f : ℝ) :
    Reduction.budget add (fun _ _ => e) (fun _ => f) x (.add (.input 7) (.input 7)) =
      f + f + e := rfl

end NumericalAdapters.TreeDotTests

/-- info: 'NumericalAdapters.TreeDot.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.TreeDot.transfer

/-- info: 'NumericalAdapters.TreeDot.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.TreeDot.mixed

/-- info: 'NumericalAdapters.Reduction.local_error_on_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Reduction.local_error_on_leaves
