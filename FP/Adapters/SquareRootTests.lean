import FP.Adapters.SquareRoot
namespace FP.Adapters.SquareRootTests

theorem negative_input_rejected :
    ¬ SquareRoot.guard (fun _ => True) (-1) := by
  norm_num [SquareRoot.guard]

theorem rounded_root_profile :
    FP.RelativeError (1 / 8) (Real.sqrt 1) (7 / 8) := by
  refine ⟨-(1 / 8), ?_, ?_⟩ <;> norm_num

theorem normalization_example :
    (1 - (1 / 8 : ℝ)) * 1 ≤ 7 / 8 ∧ 0 < (7 / 8 : ℝ) :=
  SquareRoot.normalization_denominator_of_sq
    (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) ^ 2 ≤ 1) rounded_root_profile

/-- A relative bound alone allows a result below the exact-root threshold.
This is a contract regression, not a claim about rounding an exact stored one. -/
theorem output_normality_needs_threshold :
    FP.RelativeError (1 / 8) (Real.sqrt 1) (7 / 8) ∧ ¬ (1 : ℝ) ≤ 7 / 8 :=
  ⟨rounded_root_profile, by norm_num⟩

theorem zero_cannot_normalize {u s : ℝ}
    (h : FP.RelativeError u (Real.sqrt 0) s) : s = 0 := by
  obtain ⟨d, _, he⟩ := h
  simpa using he

end FP.Adapters.SquareRootTests
