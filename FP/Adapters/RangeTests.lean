import NumericalAdapters.Range

namespace FP.Adapters.RangeTests
open FP.Range NumericalAdapters.Range
def p : Params := ⟨0, 1, 3⟩
def one : Interval := ⟨1, 1⟩
theorem exact_and_stored_are_separate :
    checkSite p one = some ⟨one, ⟨0, 2⟩⟩ := by decide +kernel
theorem feedback_uses_stored_interval :
    (checkSite p one).bind (fun c => checkAdd p c.stored one) = none ∧
    (checkSite p one).bind (fun c => checkAdd p c.exact one) ≠ none := by decide +kernel
theorem uncertain_denominator_is_inconclusive :
    checkDiv ⟨0, 0, 10⟩ one ⟨-1, 1⟩ 1 = none ∧
      (1 : ℚ) ≠ 0 := by decide +kernel
theorem negative_interval_does_not_exclude_valid_sqrt_input :
    checkSqrt ⟨0, 0, 10⟩ ⟨-1, 4⟩ ⟨0, 2⟩ = none ∧
      (-1 : ℚ) ≤ 1 ∧ (1 : ℚ) ≤ 4 := by decide +kernel
theorem cast_checks_destination :
    checkCast ⟨0, 0, 1⟩ one = none ∧ checkCast ⟨0, 0, 2⟩ one ≠ none := by decide +kernel
end FP.Adapters.RangeTests
