import FP.MixedError
import NumericalAdapters.Statistics
import FP.Adapters.Accumulation
import FP.IEEE.Software.Arithmetic
import Mathlib.Tactic.NormNum

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FP.Adapters.StatisticsTests
open NumericalAdapters.Statistics NumericalAdapters

/-- Nearest-even is deterministic and can have a nonzero mean on a singleton
input experiment: the exact 1+2^-25 is rounded to 1 in binary32. -/
theorem singleton_rounding_is_biased :
    (IEEE.Interchange.Datum.decode IEEE.fp32 0x3f800000#32).toRat? = some 1 ∧
    (IEEE.Interchange.Datum.decode IEEE.fp32 0x33000000#32).toRat? =
      some ((2:ℚ)^(-25:ℤ)) ∧
    (IEEE.Software.add IEEE.fp32 .nearestEven 0x3f800000#32 0x33000000#32).value =
      0x3f800000#32 ∧
    FP.RelativeError BinaryParameters.binary32.unitRoundoff
      (1+(2:ℝ)^(-25:ℤ)) 1 ∧
    (fun f : Unit → ℝ => f ()) (fun _ => normalized (1+(2:ℝ)^(-25:ℤ)) 1) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply FP.relativeError_of_abs BinaryParameters.binary32.unitRoundoff_pos.le
    norm_num [BinaryParameters.unitRoundoff, BinaryParameters.binary32, zpow_neg]
  · norm_num [normalized, NumericalAdapters.Statistics.residual, zpow_neg]

/-- Total real division at zero can report a zero normalized value even when
an allowed additive residual is nonzero. Keep the reconstruction condition. -/
theorem mixed_zero_requires_absolute_channel :
    FP.MixedError 0 (1/8) 0 (1/8) ∧ normalized 0 (1/8) = 0 ∧
      (1/8:ℝ) ≠ 0*(1+normalized 0 (1/8)) := by
  norm_num [FP.MixedError, normalized, NumericalAdapters.Statistics.residual]

end FP.Adapters.StatisticsTests
