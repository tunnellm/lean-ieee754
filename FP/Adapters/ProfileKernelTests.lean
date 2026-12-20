import FP.MixedError
import NumericalAdapters.ProfileKernel

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FP.Adapters.ProfileKernelTests
open NumericalAdapters.ProfileKernel

theorem mixed_zero_result_cannot_discharge_relative :
    FP.MixedError (1 / 2) (1 / 8) (0 : ℝ) (1 / 8) ∧
      FP.MixedError (1 / 2) (1 / 8) (1 / 8 : ℝ) (1 / 4) ∧
      ¬FP.RelativeError (1 / 2) (0 : ℝ) (1 / 4) := by
  constructor
  · norm_num [FP.MixedError]
  constructor
  · norm_num [FP.MixedError]
  · rintro ⟨d, _, he⟩
    norm_num at he

theorem weaker_profile_keeps_both_floors :
    lower (1 / 2) 0 0 1 1 0 = (1 / 4 : ℝ) ∧
      lower (1 / 2) (1 / 8) (1 / 8) 1 1 0 = (1 / 16 : ℝ) ∧
      upper (1 / 2) (1 / 8) (1 / 8) 0 0 0 = (5 / 16 : ℝ) := by
  norm_num [lower, upper]

end FP.Adapters.ProfileKernelTests
