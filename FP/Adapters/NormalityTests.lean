import NumericalAdapters.Normality
import FP.IEEE.Software.TotalRound

noncomputable section
namespace FP.Adapters.NormalityTests
open NumericalAdapters.Normality FP.Range FP.IEEE

theorem relative_input_does_not_imply_storage_margin :
    RoundingInput 1 2 (1 : ℝ) ∧ FP.RelativeError (1 / 4) 1 (3 / 4) ∧
      ¬NormalStorage 1 (fun x : ℝ => some x) (3 / 4) := by
  constructor
  · exact Or.inr ⟨by norm_num, by norm_num⟩
  constructor
  · exact ⟨-1 / 4, by norm_num, by norm_num⟩
  · rintro ⟨y, hy, hz | hn⟩
    · have he : y = (3 / 4 : ℝ) := (Option.some.inj hy).symm
      norm_num [he] at hz
    · have he : y = (3 / 4 : ℝ) := (Option.some.inj hy).symm
      norm_num [he] at hn

theorem exact_subnormal_profile_does_not_need_normal_input :
    FP.RelativeError 0 (1 / 4 : ℝ) (1 / 4) ∧ ¬RoundingInput 1 2 (1 / 4) := by
  constructor
  · exact ⟨0, by norm_num, by norm_num⟩
  · norm_num [RoundingInput]

theorem exact_zero_branch :
    checkRelativeRound ⟨0, 0, 0⟩ 1 Interval.zero = some Interval.zero := by decide +kernel

theorem ieee_rounded_zero_can_raise_underflow :
    let r := Software.roundWithMode fp32 .nearestEven ((2 : ℚ) ^ (-150 : ℤ))
    (Interchange.Datum.decode fp32 r.value).isZero = true ∧ r.flags .underflow = true := by
  decide +kernel

theorem ieee_exact_subnormal_has_no_underflow :
    let r := Software.roundWithMode fp32 .nearestEven ((2 : ℚ) ^ (-149 : ℤ))
    (Interchange.Datum.decode fp32 r.value).isSubnormal = true ∧
      r.flags .underflow = false ∧ r.flags .inexact = false := by
  decide +kernel

end FP.Adapters.NormalityTests
