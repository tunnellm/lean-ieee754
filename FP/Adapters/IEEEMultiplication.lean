import FP.Adapters.Multiplication
import FP.Adapters.IEEECompletion

/-! One nearest-even rounding of the exact product. Zero/normal, proved exact,
and mixed gradual-underflow profiles compose with the same multiplication.
Normal stored operands alone give no lower bound on their exact product. -/
noncomputable section
namespace FP.Adapters.IEEEMultiplication
open FP.IEEE NumericalAdapters

def model (F : Format) (i : ℝ × ℝ) : ℝ := F.roundFinite (i.1*i.2)

theorem rounding_relative (F : Format) :
    RelativeProfile id F.roundFinite F.Safe (fun _ => F.unitRoundoff) :=
  ⟨fun _ h => F.roundFinite_relativeError h⟩

theorem rounding_strong (F : Format) :
    RelativeProfile id F.roundFinite (IEEECompletion.Strong F) (fun _ => F.unitRoundoff) :=
  ⟨fun _ h => IEEECompletion.strong_relative F h⟩

theorem rounding_mixed (F : Format) :
    MixedProfile id F.roundFinite (fun x => |x| < F.overflowThreshold)
      (fun _ => F.unitRoundoff) (fun _ => F.minSubnormal/2) :=
  ⟨fun x _ => F.roundFinite_mixed_error x⟩

theorem relative_profile (F : Format) :
    RelativeProfile Multiplication.exact (model F)
      (fun i => F.Safe (i.1*i.2)) (fun _ => F.unitRoundoff) :=
  Multiplication.relative_profile (rounding_relative F)

theorem strong_profile (F : Format) :
    RelativeProfile Multiplication.exact (model F)
      (fun i => IEEECompletion.Strong F (i.1*i.2)) (fun _ => F.unitRoundoff) :=
  Multiplication.relative_profile (rounding_strong F)

theorem mixed_profile (F : Format) :
    MixedProfile Multiplication.exact (model F)
      (fun i => |i.1*i.2| < F.overflowThreshold)
      (fun _ => F.unitRoundoff) (fun _ => F.minSubnormal/2) :=
  Multiplication.mixed_profile (rounding_mixed F)

theorem exact_profile (F : Format) :
    ExactProfile Multiplication.exact (model F) (fun i => F.Representable (i.1*i.2)) :=
  Multiplication.exact_profile ⟨fun _ h => F.roundFinite_exact h⟩

theorem realizes (I : Interchange) [I.Valid]
    {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (hu : |x*y| < I.format.overflowThreshold) :
    I.decode? (Software.binary I .mul .nearestEven a b).value =
      some (model I.format (x,y)) := by
  rw [IEEECompletion.binary_rounding I .mul ha hb]
  exact if_pos hu

theorem execution_relative (I : Interchange) [I.Valid]
    {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (hg : IEEECompletion.Strong I.format (x*y)) :
    ∃ z, I.decode? (Software.binary I .mul .nearestEven a b).value = some z ∧
      FP.RelativeError I.format.unitRoundoff (x*y) z :=
  ⟨_,realizes I ha hb (IEEECompletion.strong_noOverflow I.format hg),
    (strong_profile I.format).bound (x,y) hg⟩

theorem execution_mixed (I : Interchange) [I.Valid]
    {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (hu : |x*y| < I.format.overflowThreshold) :
    ∃ z, I.decode? (Software.binary I .mul .nearestEven a b).value = some z ∧
      FP.MixedError I.format.unitRoundoff (I.format.minSubnormal/2) (x*y) z :=
  ⟨_,realizes I ha hb hu,(mixed_profile I.format).bound (x,y) hu⟩

theorem execution_exact (I : Interchange) [I.Valid]
    {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (hg : I.format.Representable (x*y)) :
    I.decode? (Software.binary I .mul .nearestEven a b).value = some (x*y) := by
  rw [realizes I ha hb (IEEECompletion.strong_noOverflow I.format (Or.inr hg))]
  exact congrArg some (I.format.roundFinite_exact hg)

end FP.Adapters.IEEEMultiplication
