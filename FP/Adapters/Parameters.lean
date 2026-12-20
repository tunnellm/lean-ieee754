import NumericalAdapters.BinaryParameters
import FP.Adapters.IEEE

/-! FP's actual format coordinates instantiate the shared parameter bridge.
The nearest-even overflow midpoint and exact-input Safe profile remain explicit. -/
noncomputable section
namespace FP.Adapters
open NumericalAdapters

def formatParameters (F : IEEE.Format) : BinaryParameters where
  precision := F.precision
  emin := F.emin
  emax := F.emax
  precision_pos := by simp [IEEE.Format.precision]
  exponent_order := F.exponent_order

theorem formatParameters_unit (F : IEEE.Format) :
    (formatParameters F).unitRoundoff = F.unitRoundoff := by
  simp only [formatParameters, BinaryParameters.unitRoundoff, IEEE.Format.unitRoundoff,
    IEEE.Format.precision, Nat.cast_add, Nat.cast_one, neg_add_rev]
  congr 1
  ring

theorem formatParameters_minNormal (F : IEEE.Format) :
    (formatParameters F).minNormal = F.minNormal := rfl

theorem formatParameters_minSubnormal (F : IEEE.Format) :
    (formatParameters F).minSubnormal = F.minSubnormal := by
  simp [formatParameters, BinaryParameters.minSubnormal, IEEE.Format.minSubnormal,
    IEEE.Format.precision]

theorem formatParameters_maxFinite (F : IEEE.Format) :
    (formatParameters F).maxFinite = F.maxFinite := by
  simp [formatParameters, BinaryParameters.maxFinite, IEEE.Format.maxFinite,
    IEEE.Format.precision]

theorem formatParameters_threshold (F : IEEE.Format) :
    (formatParameters F).overflowThreshold = F.overflowThreshold := by
  simp [formatParameters, BinaryParameters.overflowThreshold, IEEE.Format.overflowThreshold,
    IEEE.Format.precision]

theorem formatParameters_safe (F : IEEE.Format) (x : ℝ) :
    F.Safe x ↔ x = 0 ∨ (formatParameters F).minNormal ≤ |x| ∧
      |x| < (formatParameters F).overflowThreshold := by
  rw [formatParameters_minNormal, formatParameters_threshold]
  rfl

theorem binary32_parameters : formatParameters IEEE.binary32 = BinaryParameters.binary32 := rfl
theorem binary64_parameters : formatParameters IEEE.binary64 = BinaryParameters.binary64 := rfl

theorem binary32_parameterized_mixed :
    MixedContracts (nearestEvenModel IEEE.binary32) (noOverflowGuards IEEE.binary32)
      BinaryParameters.binary32.unitRoundoff (BinaryParameters.binary32.minSubnormal / 2)
      BinaryParameters.binary32.unitRoundoff (BinaryParameters.binary32.minSubnormal / 2) := by
  simpa only [← formatParameters_unit, ← formatParameters_minSubnormal, binary32_parameters]
    using nearestEven_mixed_contracts IEEE.binary32

theorem binary64_parameterized_mixed :
    MixedContracts (nearestEvenModel IEEE.binary64) (noOverflowGuards IEEE.binary64)
      BinaryParameters.binary64.unitRoundoff (BinaryParameters.binary64.minSubnormal / 2)
      BinaryParameters.binary64.unitRoundoff (BinaryParameters.binary64.minSubnormal / 2) := by
  simpa only [← formatParameters_unit, ← formatParameters_minSubnormal, binary64_parameters]
    using nearestEven_mixed_contracts IEEE.binary64

theorem binary32_parameterized_relative :
    RelativeContracts (nearestEvenModel IEEE.binary32) (safeGuards IEEE.binary32)
      BinaryParameters.binary32.unitRoundoff BinaryParameters.binary32.unitRoundoff := by
  simpa only [← formatParameters_unit, binary32_parameters]
    using nearestEven_relative_contracts IEEE.binary32

theorem binary64_parameterized_relative :
    RelativeContracts (nearestEvenModel IEEE.binary64) (safeGuards IEEE.binary64)
      BinaryParameters.binary64.unitRoundoff BinaryParameters.binary64.unitRoundoff := by
  simpa only [← formatParameters_unit, binary64_parameters]
    using nearestEven_relative_contracts IEEE.binary64

end FP.Adapters
