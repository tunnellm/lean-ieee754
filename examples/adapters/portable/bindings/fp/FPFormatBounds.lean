import FPAdapter

noncomputable section
namespace FPFormatBounds
open FP.IEEE

structure Bounds (F : Format) : Prop where
  unit : F.unitRoundoff ≤ 1/1000
  floor : F.minSubnormal/2 ≤ 1/1000
  minimum : F.minNormal ≤ 1/4
  maximum : 20 < F.overflowThreshold

theorem bounds32 : Bounds FP.IEEE.binary32 := by
  constructor
  · norm_num [Format.unitRoundoff,Format.precision,FP.IEEE.binary32]
  · have h : FP.IEEE.binary32.minSubnormal ≤ (2 : ℝ)^(-10 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num [Format.minSubnormal,FP.IEEE.binary32])
    norm_num at h ⊢
    linarith
  · calc
      _ ≤ (2 : ℝ)^(-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num [FP.IEEE.binary32])
      _ = _ := by norm_num
  · norm_num [Format.overflowThreshold,FP.IEEE.binary32]

set_option exponentiation.threshold 1100 in
theorem bounds64 : Bounds FP.IEEE.binary64 := by
  constructor
  · norm_num [Format.unitRoundoff,Format.precision,FP.IEEE.binary64]
  · have h : FP.IEEE.binary64.minSubnormal ≤ (2 : ℝ)^(-10 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num [Format.minSubnormal,FP.IEEE.binary64])
    norm_num at h ⊢
    linarith
  · calc
      _ ≤ (2 : ℝ)^(-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num [FP.IEEE.binary64])
      _ = _ := by norm_num
  · norm_num [Format.overflowThreshold,FP.IEEE.binary64]

end FPFormatBounds
