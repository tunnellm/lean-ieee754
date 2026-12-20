import FloatLibNumericalAdapter

noncomputable section
namespace FloatLibFormatBounds
open FloatLib.Floats.Formats.BinaryInterchange

structure Bounds (fmt : FloatFormat) : Prop where
  unit : Model.unitRoundoffAt fmt ≤ 1/1000
  floor : Model.underflowErrorAt fmt ≤ 1/1000
  minimum : Model.minNormalAt fmt ≤ 1/4
  maximum : 20 ≤ Model.toReal (Model.posMaxFinite fmt)

theorem bounds32 : Bounds FloatFormat.binary32 := by
  constructor
  · rw [Model.unitRoundoffAt_eq]
    norm_num [FloatFormat.binary32]
  · rw [Model.underflowErrorAt_eq]
    calc
      _ ≤ (2 : ℝ)^(-10 : ℤ) := zpow_le_zpow_right₀ (by norm_num)
        (by norm_num [FloatFormat.binary32,FloatFormat.minSubnormalExponent,FloatFormat.minNormalExponent])
      _ ≤ _ := by norm_num
  · change (2 : ℝ)^FloatFormat.binary32.minNormalExponent ≤ 1/4
    calc
      _ ≤ (2 : ℝ)^(-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by decide)
      _ = _ := by norm_num
  · rw [Model.toReal_posMaxFinite]
    norm_num [Model.pow2,Model.bpow,FloatFormat.binary32,FloatFormat.maxFiniteFracField,
      FloatFormat.fracMaskNat,FloatFormat.maxNormalExponent,FloatFormat.maxFiniteExpField,
      FloatFormat.Encoding.maxFiniteExponent,FloatLib.Floats.Formats.Flocq.bpow,
      FloatLib.Numerics.binaryRadix,FloatLib.Numerics.Radix.toReal]

set_option exponentiation.threshold 1100 in
theorem bounds64 : Bounds FloatFormat.binary64 := by
  constructor
  · rw [Model.unitRoundoffAt_eq]
    norm_num [FloatFormat.binary64]
  · rw [Model.underflowErrorAt_eq]
    calc
      _ ≤ (2 : ℝ)^(-10 : ℤ) := zpow_le_zpow_right₀ (by norm_num)
        (by norm_num [FloatFormat.binary64,FloatFormat.minSubnormalExponent,FloatFormat.minNormalExponent])
      _ ≤ _ := by norm_num
  · change (2 : ℝ)^FloatFormat.binary64.minNormalExponent ≤ 1/4
    calc
      _ ≤ (2 : ℝ)^(-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by decide)
      _ = _ := by norm_num
  · rw [Model.toReal_posMaxFinite]
    norm_num [Model.pow2,Model.bpow,FloatFormat.binary64,FloatFormat.maxFiniteFracField,
      FloatFormat.fracMaskNat,FloatFormat.maxNormalExponent,FloatFormat.maxFiniteExpField,
      FloatFormat.Encoding.maxFiniteExponent,FloatLib.Floats.Formats.Flocq.bpow,
      FloatLib.Numerics.binaryRadix,FloatLib.Numerics.Radix.toReal]

end FloatLibFormatBounds
