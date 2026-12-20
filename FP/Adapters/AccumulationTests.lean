import FP.Adapters.Accumulation
import FP.Adapters.Parameters

namespace FP.Adapters.AccumulationTests
open NumericalAdapters FP.IEEE

theorem binary32_count_valid (n : ℕ) :
    (n : ℝ) * binary32.unitRoundoff < 1 ↔ n < 2 ^ (24 : ℕ) := by
  rw [← formatParameters_unit, binary32_parameters]
  exact BinaryParameters.binary32.count_valid_iff n

theorem binary64_count_valid (n : ℕ) :
    (n : ℝ) * binary64.unitRoundoff < 1 ↔ n < 2 ^ (53 : ℕ) := by
  rw [← formatParameters_unit, binary64_parameters]
  exact BinaryParameters.binary64.count_valid_iff n

example : ¬ (2 ^ (24 : ℕ) : ℝ) * binary32.unitRoundoff < 1 := by
  exact not_lt_of_ge (by norm_num [Format.unitRoundoff, binary32])
example : ¬ (2 ^ (53 : ℕ) : ℝ) * binary64.unitRoundoff < 1 := by
  norm_num [Format.unitRoundoff, binary64]

example : binary32.unitRoundoff ≤ 1 / 1000 := by
  rw [← formatParameters_unit, binary32_parameters]
  have h := BinaryParameters.binary32.unitRoundoff_le_of_precision (k := 10) (by decide)
  norm_num at h ⊢
  linarith
example : binary64.unitRoundoff ≤ 1 / 1000 := by
  rw [← formatParameters_unit, binary64_parameters]
  have h := BinaryParameters.binary64.unitRoundoff_le_of_precision (k := 10) (by decide)
  norm_num at h ⊢
  linarith

end FP.Adapters.AccumulationTests
