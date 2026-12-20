import FP.Adapters.IEEECompletion
import FP.IEEE.Software.FMA
import NumericalAdapters.Profiles

/-! Nearest-even single-rounding FMA contracts and finite word refinement. -/
noncomputable section
namespace FP.Adapters.IEEEFMA
open FP.IEEE FP.IEEE.Interchange NumericalAdapters.Profiles

def exact (i : ℝ × ℝ × ℝ) : ℝ := i.1*i.2.1+i.2.2
def model (F : Format) (i : ℝ × ℝ × ℝ) : ℝ := F.roundFinite (exact i)
def run (I : Interchange) [I.Valid] (a b c : I.Word) : I.Word :=
  (Software.fma I .nearestEven a b c).value

theorem relative_profile (F : Format) :
    RelativeProfile exact (model F) (fun i => IEEECompletion.Strong F (exact i))
      (fun _ => F.unitRoundoff) :=
  ⟨fun _ h => IEEECompletion.strong_relative F h⟩

theorem mixed_profile (F : Format) :
    MixedProfile exact (model F) (fun i => |exact i| < F.overflowThreshold)
      (fun _ => F.unitRoundoff) (fun _ => F.minSubnormal/2) :=
  ⟨fun _ _ => F.roundFinite_mixed_error _⟩

theorem exact_profile (F : Format) :
    ExactProfile exact (model F) (fun i => F.Representable (exact i)) :=
  ⟨fun _ h => F.roundFinite_exact h⟩

/-- The existing software FMA refinement, without a source-library dependency. -/
theorem realizes (I : Interchange) [I.Valid] {a b c : I.Word} {x y z : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y) (hc : I.decode? c = some z)
    (hu : |x*y+z| < I.format.overflowThreshold) :
    I.decode? (run I a b c) = some (I.format.roundFinite (x*y+z)) := by
  rw [← Datum.toRat?_decode] at ha hb hc
  obtain ⟨p,hp,hpx⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨q,hq,hqy⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨r,hr,hrz⟩ := Option.map_eq_some_iff.mp hc
  have h := Software.mixedFma_even_cast I I I I a b c p q r hp hq hr
  simp only [hpx,hqy,hrz,Format.round?,if_pos hu] at h
  exact h
end FP.Adapters.IEEEFMA
