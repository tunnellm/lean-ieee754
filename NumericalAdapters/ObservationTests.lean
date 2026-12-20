import NumericalAdapters.Observation

namespace NumericalAdapters.ObservationTests
open Observation

example : (zero false : Observation Nat) ≠ zero true := by simp
example : (zero false : Observation Nat).toReal? = (zero true : Observation Nat).toReal? := rfl
example (x : ℝ) : (subnormal x : Observation Unit) ≠ normal x ∧
    (subnormal x : Observation Unit).toReal? = some x := ⟨by simp, rfl⟩
example : (infinity true : Observation Unit) ≠ infinity false ∧
    (infinity false : Observation Unit).toReal? = none := ⟨by simp, rfl⟩
example : nan false true 3 ≠ nan false false 3 := by simp
example : nan false false 1 ≠ nan false false 2 := by simp
example : (nan true true 1).toReal? = none := rfl

example : ¬ Nonempty (PayloadCodec Bool Unit) := by
  rintro ⟨c⟩
  exact Bool.false_ne_true (c.injective (Subsingleton.elim _ _))

end NumericalAdapters.ObservationTests

/-- info: 'NumericalAdapters.Observation.map_toReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Observation.map_toReal

/-- info: 'NumericalAdapters.Observation.nan_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Observation.nan_eq

/-- info: 'NumericalAdapters.Observation.payload_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Observation.payload_loss

/-- info: 'NumericalAdapters.Observation.PayloadCodec.injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Observation.PayloadCodec.injective

/-- info: 'NumericalAdapters.Observation.Encoding.eq_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Observation.Encoding.eq_iff
