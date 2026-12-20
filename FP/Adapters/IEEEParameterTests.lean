import FP.Adapters.Parameters
namespace FP.Adapters.IEEEParameterTests
open NumericalAdapters FP.IEEE
theorem binary32_mixed_affine (a b c : fp32.Word) (x y z : ℝ)
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y)
    (hc : fp32.decode? c = some z)
    (hm : |x * y| < BinaryParameters.binary32.overflowThreshold)
    (hs : |binary32.roundFinite (x * y) + z| < BinaryParameters.binary32.overflowThreshold) :
    ∃ r, fp32.decode? ((nearestEvenExecution fp32).mulAdd a b c) = some r ∧
      |r - (x * y + z)| ≤
        (1 + BinaryParameters.binary32.unitRoundoff) *
          (BinaryParameters.binary32.unitRoundoff * |x * y| +
            BinaryParameters.binary32.minSubnormal / 2) +
        BinaryParameters.binary32.unitRoundoff * |x * y + z| +
          BinaryParameters.binary32.minSubnormal / 2 := by
  have hu : 0 ≤ BinaryParameters.binary32.unitRoundoff := by
    rw [← binary32_parameters, formatParameters_unit]
    exact binary32.unitRoundoff_pos.le
  have hm' : (noOverflowGuards binary32).mul x y := by
    change |x * y| < binary32.overflowThreshold
    simpa only [← binary32_parameters, formatParameters_threshold] using hm
  have hs' : (noOverflowGuards binary32).add ((nearestEvenModel binary32).mul x y) z := by
    change |binary32.roundFinite (x * y) + z| < binary32.overflowThreshold
    simpa only [← binary32_parameters, formatParameters_threshold] using hs
  exact binary32_parameterized_mixed.mulAdd_bound (nearestEven_realizes fp32)
    hu ha hb hc hm' hs'

theorem binary64_relative_affine (a b c : fp64.Word) (x y z : ℝ)
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y)
    (hc : fp64.decode? c = some z)
    (hm : x * y = 0 ∨ BinaryParameters.binary64.minNormal ≤ |x * y| ∧
      |x * y| < BinaryParameters.binary64.overflowThreshold)
    (hs : binary64.roundFinite (x * y) + z = 0 ∨
      BinaryParameters.binary64.minNormal ≤ |binary64.roundFinite (x * y) + z| ∧
      |binary64.roundFinite (x * y) + z| < BinaryParameters.binary64.overflowThreshold) :
    ∃ p r deltaMul deltaAdd : ℝ,
      fp64.decode? (Software.mul fp64 .nearestEven a b).value = some p ∧
      fp64.decode? ((nearestEvenExecution fp64).mulAdd a b c) = some r ∧
      |deltaMul| ≤ BinaryParameters.binary64.unitRoundoff ∧ p = (x * y) * (1 + deltaMul) ∧
      |deltaAdd| ≤ BinaryParameters.binary64.unitRoundoff ∧ r = (p + z) * (1 + deltaAdd) := by
  have hm' : (safeGuards binary64).mul x y :=
    (formatParameters_safe binary64 (x * y)).mpr (by
      simpa only [binary64_parameters] using hm)
  have hs' : (safeGuards binary64).add ((nearestEvenModel binary64).mul x y) z :=
    (formatParameters_safe binary64 (binary64.roundFinite (x * y) + z)).mpr (by
      simpa only [binary64_parameters] using hs)
  exact binary64_parameterized_relative.mulAdd_witness
    (nearestEven_relative_realizes fp64) ha hb hc hm' hs'
end FP.Adapters.IEEEParameterTests
