import NumericalAdapters.Compensated
import FP.IEEE.Software.Arithmetic
import Mathlib.Tactic.NormNum

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FP.Adapters.CompensatedTests
open NumericalAdapters.Compensated

private def run32 : Op → BitVec 32 → BitVec 32 → BitVec 32
  | .add => fun a b => (IEEE.Software.add IEEE.fp32 .nearestEven a b).value
  | .sub => fun a b => (IEEE.Software.sub IEEE.fp32 .nearestEven a b).value

/-- Reversing the FastTwoSum order loses the residual, even with finite normal
inputs and a finite normal main sum: 1 + 2^25 yields (2^25,0). -/
theorem wrong_orientation32 :
    let r := execute run32 (seed 0x3f800000#32 0x4c000000#32 0x4c000000#32) correction
    r 2 = 0x4c000000#32 ∧ r 4 = 0#32 := by decide +kernel

/-- Exact reconstruction can include a subnormal result. -/
theorem exact_subnormal32 :
    let r := execute run32 (seed 0x00800000#32 0x807fffff#32 0x807fffff#32) correction
    r 2 = 1#32 ∧ r 4 = 0#32 := by decide +kernel

/-- Both correction-site allowances can be attained. An additive allowance
at zero cannot discharge a pure multiplicative conclusion. -/
theorem positive_correction_defect :
    |(1/8:ℝ) - (0-0)| ≤ 1/8 ∧
    |(1/4:ℝ) - (1/8+0)| ≤ 1/8 ∧
    |(0:ℝ) + 1/4 - (0+0)| = 1/4 ∧
    ∀ u : ℝ, ¬FP.RelativeError u 0 (1/4) := by
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · norm_num
  · intro u
    rintro ⟨d, _, h⟩
    norm_num at h

end FP.Adapters.CompensatedTests
