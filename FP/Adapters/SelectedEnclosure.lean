import FP.Adapters.ModeProfile
import NumericalAdapters.Enclosure

namespace FP.Adapters.Directed
open FP.IEEE Interchange NumericalAdapters

variable (I : Interchange) [I.Valid]

/-- Reject overflow, including finite saturation. Never turn a nonfinite
output into a real bound. -/
def endpoint (m : Mode) (x : ℚ) : Option ℚ :=
  let r := Software.roundWithMode I (ModeProfile.toIEEE m) x false
  if r.flags .overflow then none else (Datum.decode I r.value).toRat?

theorem projection (m : Mode) {x y : ℚ} (h : endpoint I m x = some y) :
    (y : ℝ) = ModeProfile.round I.format m x := by
  have hr := Software.roundWithMode_spec I (ModeProfile.toIEEE m) x false
  unfold endpoint at h
  dsimp only at h
  split at h
  next => contradiction
  next ho =>
    have hf := hr.finite (fun hh => ho (hr.flags.overflow.mpr hh))
    rw [← Datum.toRat?_decode, h] at hf
    exact Option.some.inj hf

def supplier : Enclosure.Supplier where
  down := endpoint I .towardNegative
  up := endpoint I .towardPositive
  lower x y h := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [projection I _ h]
    exact Spec.roundWithMode_down _ _
  upper x y h := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [projection I _ h]
    exact Spec.roundWithMode_up _ _

end FP.Adapters.Directed
