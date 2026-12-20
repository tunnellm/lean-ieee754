import FP.Adapters.Division
import FP.Adapters.IEEEMultiplication

/-! One nearest-even quotient rounding. A nonzero stored denominator is
independent of the exact quotient's upper/lower range or exactness. Rounding
profiles reuse the multiplication supplier, preserving gradual underflow. -/
noncomputable section
namespace FP.Adapters.IEEEDivision
open FP.IEEE NumericalAdapters

def model (F : Format) (i : ℝ × ℝ) : ℝ := F.roundFinite (i.1/i.2)

theorem relative_profile (F : Format) :
    RelativeProfile Division.exact (model F) (Division.guard F.Safe)
      (fun _ => F.unitRoundoff) :=
  Division.relative_profile (IEEEMultiplication.rounding_relative F)

theorem strong_profile (F : Format) :
    RelativeProfile Division.exact (model F) (Division.guard (IEEECompletion.Strong F))
      (fun _ => F.unitRoundoff) :=
  Division.relative_profile (IEEEMultiplication.rounding_strong F)

theorem mixed_profile (F : Format) :
    MixedProfile Division.exact (model F)
      (Division.guard (fun x => |x| < F.overflowThreshold))
      (fun _ => F.unitRoundoff) (fun _ => F.minSubnormal/2) :=
  Division.mixed_profile (IEEEMultiplication.rounding_mixed F)

theorem exact_profile (F : Format) :
    ExactProfile Division.exact (model F) (Division.guard F.Representable) :=
  ⟨fun _ h => F.roundFinite_exact h.2⟩

theorem realizes (I : Interchange) [I.Valid] {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (hy : y ≠ 0) (hu : |x/y| < I.format.overflowThreshold) :
    I.decode? (Software.div I .nearestEven a b).value =
      some (model I.format (x,y)) := by
  rw [IEEECompletion.divide_rounding I ha hb hy]
  exact if_pos hu

theorem execution_relative (I : Interchange) [I.Valid] {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (hy : y ≠ 0) (hg : IEEECompletion.Strong I.format (x/y)) :
    ∃ z, I.decode? (Software.div I .nearestEven a b).value = some z ∧
      FP.RelativeError I.format.unitRoundoff (x/y) z :=
  ⟨_,realizes I ha hb hy (IEEECompletion.strong_noOverflow I.format hg),
    (strong_profile I.format).bound (x,y) ⟨hy,hg⟩⟩

theorem execution_mixed (I : Interchange) [I.Valid] {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (hy : y ≠ 0) (hu : |x/y| < I.format.overflowThreshold) :
    ∃ z, I.decode? (Software.div I .nearestEven a b).value = some z ∧
      FP.MixedError I.format.unitRoundoff (I.format.minSubnormal/2) (x/y) z :=
  ⟨_,realizes I ha hb hy hu,(mixed_profile I.format).bound (x,y) ⟨hy,hu⟩⟩

theorem execution_exact (I : Interchange) [I.Valid] {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (hy : y ≠ 0) (hg : I.format.Representable (x/y)) :
    I.decode? (Software.div I .nearestEven a b).value = some (x/y) := by
  rw [realizes I ha hb hy (IEEECompletion.strong_noOverflow I.format (Or.inr hg))]
  exact congrArg some (I.format.roundFinite_exact hg)

theorem execution_zero (I : Interchange) [I.Valid] {a b : I.Word} {y : ℝ}
    (ha : I.decode? a = some 0) (hb : I.decode? b = some y) (hy : y ≠ 0) :
    I.decode? (Software.div I .nearestEven a b).value = some 0 := by
  simpa only [zero_div] using
    execution_exact I ha hb hy (by simpa only [zero_div] using I.format.representable_zero)

end FP.Adapters.IEEEDivision
