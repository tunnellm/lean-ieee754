import FP.Adapters.ComputedError
namespace FP.Adapters.ComputedErrorTests

theorem forward_half : FP.RelativeError (1 / 2) 1 (1 / 2) := by
  refine ⟨-(1 / 2), ?_, ?_⟩ <;> norm_num

theorem converted_budget :
    (1 / 2 : ℝ) ≠ 0 ∧ ComputedError.ratio 1 (1 / 2) ≤ (1 / 2) / (1 - 1 / 2) :=
  ComputedError.forward_to_ratio (by norm_num) (by norm_num) forward_half (by norm_num)

/-- The original forward budget would give a false inverse contract. -/
theorem nominal_inverse_false : ¬ InverseRelativeError (1 / 2) 1 (1 / 2) := by
  intro h
  have hr := ComputedError.ratio_of_inverse h (by norm_num)
  norm_num [ComputedError.ratio] at hr

/-- Lean's total division makes the zero-denominator ratio zero even when the
inverse witness is impossible. This case is excluded by the ratio interface. -/
theorem zero_ratio_not_inverse :
    ComputedError.ratio 1 0 = 0 ∧ ¬ InverseRelativeError 0 1 0 := by
  constructor
  · norm_num [ComputedError.ratio]
  · rintro ⟨d, _, he⟩
    norm_num at he

end FP.Adapters.ComputedErrorTests
