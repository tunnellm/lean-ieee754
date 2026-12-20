import FP.Adapters.Profiles
import NumericalAdapters.Elementary
import FP.IEEE.Software.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FP.Adapters.ElementaryTests
open NumericalAdapters.Elementary

/-- Positive exact exp does not establish a positive rounded exp under a
mixed error profile; a zero result cannot satisfy a small relative profile. -/
theorem mixed_exp_can_be_zero (x u : ℝ) (hu : u < 1) :
    FP.MixedError 0 (Real.exp x) (Real.exp x) 0 ∧
    ¬ FP.RelativeError u (Real.exp x) 0 := by
  constructor
  · simp [FP.MixedError,abs_of_pos (Real.exp_pos x)]
  · intro h
    have hb := FP.Adapters.relative_abs_bound h
    have hp := Real.exp_pos x
    simp only [zero_sub,abs_neg,abs_of_pos hp] at hb
    nlinarith

/-- Total real log at zero is not the positive-domain product identity. -/
theorem log_zero_requires_domain : Real.log (0:ℝ) = 0 ∧
    Real.log (0:ℝ)-1 ≠ Real.log (1+(-1:ℝ)) := by
  norm_num

/-- Binary32 product-stage evaluation order changes intermediate range:
(2^100*2^100)*2^-100 overflows, 2^100*(2^100*2^-100) stays finite. -/
theorem product_order_changes_finiteness :
    (IEEE.Software.mul IEEE.fp32 .nearestEven
      (IEEE.Software.mul IEEE.fp32 .nearestEven 0x71800000#32 0x71800000#32).value
      0x0d800000#32).value = 0x7f800000#32 ∧
    (IEEE.Software.mul IEEE.fp32 .nearestEven 0x71800000#32
      (IEEE.Software.mul IEEE.fp32 .nearestEven 0x71800000#32 0x0d800000#32).value).value =
      0x71800000#32 := by
  constructor <;> decide +kernel

end FP.Adapters.ElementaryTests
