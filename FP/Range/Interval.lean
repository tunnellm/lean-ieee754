import NumericalAdapters.Range
import FP.IEEE.Representation
-- Preserve the mixed-error API for callers importing only this module.
import FP.MixedError

namespace FP.Range

def Params.ofFormat (F : FP.IEEE.Format) : Params :=
  ⟨(2 : ℚ) ^ (-(F.fractionBits : ℤ) - 1),
   (2 : ℚ) ^ (F.emin - F.fractionBits) / 2,
   ((2 : ℚ) ^ (F.fractionBits + 1) - 1 / 2) * (2 : ℚ) ^ (F.emax - F.fractionBits)⟩

@[simp] theorem Params.ofFormat_u (F : FP.IEEE.Format) :
    ((Params.ofFormat F).u : ℝ) = F.unitRoundoff := by
  simp [Params.ofFormat, FP.IEEE.Format.unitRoundoff]
@[simp] theorem Params.ofFormat_ε (F : FP.IEEE.Format) :
    ((Params.ofFormat F).ε : ℝ) = F.minSubnormal / 2 := by
  simp [Params.ofFormat, FP.IEEE.Format.minSubnormal]
@[simp] theorem Params.ofFormat_threshold (F : FP.IEEE.Format) :
    ((Params.ofFormat F).threshold : ℝ) = F.overflowThreshold := by
  simp [Params.ofFormat, FP.IEEE.Format.overflowThreshold]

theorem checkRound_sound (F : FP.IEEE.Format) {I J : Interval} {x : ℝ}
    (hx : I.Contains x) (hc : checkRound (.ofFormat F) I = some J) :
    |x| < F.overflowThreshold ∧ J.Contains (F.roundFinite x) := by
  simpa only [Params.ofFormat_threshold] using
    checkRound_of_error (p := .ofFormat F) (round := F.roundFinite)
      (by unfold Params.ofFormat; positivity)
      (fun x _ => by simpa using F.roundFinite_mixed_error x) hx hc

end FP.Range
