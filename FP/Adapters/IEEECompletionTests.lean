import FP.Adapters.IEEECompletion
import Mathlib.Tactic.NormNum

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FP.Adapters.IEEECompletionTests
open FP.IEEE FP.IEEE.Interchange IEEECompletion

theorem exact_subnormal32 :
    Strong binary32 ((2:ℝ)^(-149:ℤ)) ∧
    ¬ binary32.Safe ((2:ℝ)^(-149:ℤ)) ∧
    fp32.decode? (Software.add fp32 .nearestEven 0x00000000#32 0x00000001#32).value =
      some ((2:ℝ)^(-149:ℤ)) := by
  have hq : (Datum.decode fp32 0x00000001#32).toRat? = some ((2:ℚ)^(-149:ℤ)) := by
    decide +kernel
  have hd : fp32.decode? 0x00000001#32 = some ((2:ℝ)^(-149:ℤ)) := by
    rw [← Datum.toRat?_decode,hq]
    simp
  refine ⟨Or.inr (decode_representable fp32 hd),?_,?_⟩
  · norm_num [Format.Safe,Format.minNormal,binary32,zpow_neg]
  · have hz : fp32.decode? 0x00000000#32 = some 0 := by
      rw [← Datum.toRat?_decode]
      have hzq : (Datum.decode fp32 0x00000000#32).toRat? = some 0 := by decide +kernel
      rw [hzq]
      simp
    have h := binary_realizes fp32 .add hz hd (by
      simpa only [Strong,Spec.binaryExact,zero_add] using Or.inr (decode_representable fp32 hd))
    simpa only [Software.add,IEEECompletion.add_zero] using h

/-- IEEE underflow is allowed by the mixed profile; the globally relative
analysis completion differs at this site, so agreement is essential. -/
theorem underflow_is_not_global_completion32 :
    (Software.mul fp32 .nearestEven 0x00000001#32 0x3f000000#32).value = 0x00000000#32 ∧
    binary binary32 .mul ((2:ℝ)^(-149:ℤ)) (1/2) ≠ 0 := by
  constructor
  · decide +kernel
  · intro hz
    have h := FP.Adapters.relative_abs_bound
      (binary_relative binary32 .mul ((2:ℝ)^(-149:ℤ)) (1/2))
    rw [hz] at h
    norm_num [Spec.binaryExact,Format.unitRoundoff,binary32,zpow_neg] at h

theorem underflow_is_not_global_completion64 :
    (Software.mul fp64 .nearestEven 0x0000000000000001#64 0x3fe0000000000000#64).value =
      0x0000000000000000#64 ∧
    binary binary64 .mul ((2:ℝ)^(-1074:ℤ)) (1/2) ≠ 0 := by
  constructor
  · decide +kernel
  · intro hz
    have h := FP.Adapters.relative_abs_bound
      (binary_relative binary64 .mul ((2:ℝ)^(-1074:ℤ)) (1/2))
    rw [hz] at h
    norm_num [Spec.binaryExact,Format.unitRoundoff,binary64,zpow_neg] at h

theorem both_signed_sqrt_zeros :
    (∀ sign, fp32.decode? (Software.sqrt fp32 .nearestEven (Datum.zero sign).encode).value =
      some (IEEECompletion.sqrt binary32 0)) ∧
    (∀ sign, fp64.decode? (Software.sqrt fp64 .nearestEven (Datum.zero sign).encode).value =
      some (IEEECompletion.sqrt binary64 0)) :=
  ⟨sqrt_zero_realizes fp32,sqrt_zero_realizes fp64⟩

end FP.Adapters.IEEECompletionTests
