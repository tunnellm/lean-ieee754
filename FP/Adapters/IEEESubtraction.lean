import FP.Adapters.Subtraction
import FP.Adapters.IEEEAddition

/-! Stored nearest-even subtraction reuses addition's lattice/relative laws
through exact negation. The execution proof is for Software.binary sub itself,
with explicit finite inputs and upper guard. -/
noncomputable section
namespace FP.Adapters.IEEESubtraction
open FP.IEEE NumericalAdapters

def model (F : Format) (i : ℝ × ℝ) : ℝ := F.roundFinite (i.1-i.2)
def storedGuard (F : Format) (i : ℝ × ℝ) : Prop :=
  F.Representable i.1 ∧ F.Representable i.2 ∧ |i.1-i.2| < F.overflowThreshold

theorem relative_profile (F : Format) :
    RelativeProfile Subtraction.exact (model F) (storedGuard F) (fun _ => F.unitRoundoff) := by
  constructor
  intro i hg
  have h := (IEEEAddition.relative_profile F).comap (fun j : ℝ × ℝ => (j.1,-j.2))
  have hi : IEEEAddition.storedGuard F (i.1,-i.2) :=
    ⟨hg.1,F.representable_neg hg.2.1,by simpa only [← sub_eq_add_neg] using hg.2.2⟩
  simpa only [Addition.exact,Subtraction.exact,IEEEAddition.model,model,← sub_eq_add_neg]
    using h.bound i hi

theorem mixed_profile (F : Format) :
    MixedProfile Subtraction.exact (model F)
      (fun i => |i.1-i.2| < F.overflowThreshold)
      (fun _ => F.unitRoundoff) (fun _ => F.minSubnormal/2) := by
  constructor
  intro i hi
  simpa only [Addition.exact,Subtraction.exact,IEEEAddition.model,model,← sub_eq_add_neg]
    using ((IEEEAddition.mixed_profile F).comap (fun j : ℝ × ℝ => (j.1,-j.2))).bound i
      (by simpa only [← sub_eq_add_neg] using hi)

theorem tiny_exact (F : Format) {x y : ℝ}
    (hx : F.Representable x) (hy : F.Representable y)
    (ht : |x-y| < 2*F.minNormal) : F.roundFinite (x-y) = x-y := by
  simpa only [← sub_eq_add_neg] using
    IEEEAddition.tiny_exact F hx (F.representable_neg hy)
      (by simpa only [← sub_eq_add_neg] using ht)

theorem tiny_representable (F : Format) {i : ℝ × ℝ}
    (hg : storedGuard F i) (ht : |i.1-i.2| < 2*F.minNormal) :
    F.Representable (i.1-i.2) := by
  rw [← tiny_exact F hg.1 hg.2.1 ht]
  exact F.roundFinite_representable hg.2.2

theorem realizes (I : Interchange) [I.Valid]
    {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (ho : |x-y| < I.format.overflowThreshold) :
    I.decode? (Software.binary I .sub .nearestEven a b).value =
      some (model I.format (x,y)) := by
  rw [IEEECompletion.binary_rounding I .sub ha hb]
  exact if_pos ho

theorem execution_relative (I : Interchange) [I.Valid]
    {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (ho : |x-y| < I.format.overflowThreshold) :
    ∃ z, I.decode? (Software.binary I .sub .nearestEven a b).value = some z ∧
      FP.RelativeError I.format.unitRoundoff (x-y) z :=
  ⟨_,realizes I ha hb ho,(relative_profile I.format).bound (x,y)
    ⟨IEEECompletion.decode_representable I ha,IEEECompletion.decode_representable I hb,ho⟩⟩

theorem execution_mixed (I : Interchange) [I.Valid]
    {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (ho : |x-y| < I.format.overflowThreshold) :
    ∃ z, I.decode? (Software.binary I .sub .nearestEven a b).value = some z ∧
      FP.MixedError I.format.unitRoundoff (I.format.minSubnormal/2) (x-y) z :=
  ⟨_,realizes I ha hb ho,(mixed_profile I.format).bound (x,y) ho⟩

theorem execution_tiny_exact (I : Interchange) [I.Valid]
    {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (ho : |x-y| < I.format.overflowThreshold) (ht : |x-y| < 2*I.format.minNormal) :
    I.decode? (Software.binary I .sub .nearestEven a b).value = some (x-y) := by
  rw [realizes I ha hb ho]
  exact congrArg some (tiny_exact I.format
    (IEEECompletion.decode_representable I ha) (IEEECompletion.decode_representable I hb) ht)

theorem cancellation_zero (I : Interchange) [I.Valid]
    {a b : I.Word} {x : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some x) :
    I.decode? (Software.binary I .sub .nearestEven a b).value = some 0 := by
  rw [realizes I ha hb (by simpa using I.format.overflowThreshold_pos)]
  simp [model]

end FP.Adapters.IEEESubtraction
