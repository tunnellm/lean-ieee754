import FP.Adapters.Addition
import FP.Adapters.IEEENearest
import FP.IEEE.RoundingBounds

/-! Nearest-even addition of stored operands. Tiny lattice sums are exact, so
the relative profile permits subnormal operands and cancellation. Finite
execution is still guarded above, and signed zeros are projected to real zero. -/
noncomputable section
namespace FP.Adapters.IEEEAddition
open FP.IEEE NumericalAdapters

def model (F : Format) (i : ℝ × ℝ) : ℝ := F.roundFinite (i.1+i.2)
def storedGuard (F : Format) (i : ℝ × ℝ) : Prop :=
  F.Representable i.1 ∧ F.Representable i.2 ∧ |i.1+i.2| < F.overflowThreshold

theorem tiny_exact (F : Format) {x y : ℝ}
    (hx : F.Representable x) (hy : F.Representable y)
    (ht : |x+y| < 2*F.minNormal) : F.roundFinite (x+y) = x+y := by
  obtain ⟨k,hk⟩ := F.add_min_lattice hx hy
  rw [hk]
  exact F.roundFinite_small_lattice k (by simpa only [← hk] using ht)

theorem tiny_representable (F : Format) {i : ℝ × ℝ}
    (hg : storedGuard F i) (ht : |i.1+i.2| < 2*F.minNormal) :
    F.Representable (i.1+i.2) := by
  rw [← tiny_exact F hg.1 hg.2.1 ht]
  exact F.roundFinite_representable hg.2.2

theorem relative_profile (F : Format) :
    RelativeProfile Addition.exact (model F) (storedGuard F) (fun _ => F.unitRoundoff) := by
  apply Addition.relative_profile (S := F.Representable)
    (add := fun x y => F.roundFinite (x+y))
    (guard := fun x y => F.Representable x ∧ F.Representable y ∧ |x+y| < F.overflowThreshold)
    F.minNormal F.unitRoundoff F.unitRoundoff_pos.le
  · intro x y hg
    exact ⟨F.roundFinite_representable hg.2.2,
      fun z hz => by simpa only [abs_sub_comm] using F.roundFinite_nearest (x+y) z hz⟩
  · intro x y hg ht
    exact tiny_representable F (i := (x,y)) hg (by
      have hp : 0 < F.minNormal := by unfold Format.minNormal; positivity
      linarith)
  · intro x y hg hl
    exact F.roundFinite_relativeError (Or.inr ⟨hl,hg.2.2⟩)

theorem mixed_profile (F : Format) :
    MixedProfile Addition.exact (model F)
      (fun i => |i.1+i.2| < F.overflowThreshold)
      (fun _ => F.unitRoundoff) (fun _ => F.minSubnormal/2) :=
  ⟨fun i _ => F.roundFinite_mixed_error (i.1+i.2)⟩

theorem realizes (I : Interchange) [I.Valid]
    {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (ho : |x+y| < I.format.overflowThreshold) :
    I.decode? (Software.binary I .add .nearestEven a b).value =
      some (model I.format (x,y)) := by
  rw [IEEECompletion.binary_rounding I .add ha hb]
  exact if_pos ho

theorem execution_relative (I : Interchange) [I.Valid]
    {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (ho : |x+y| < I.format.overflowThreshold) :
    ∃ z, I.decode? (Software.binary I .add .nearestEven a b).value = some z ∧
      FP.RelativeError I.format.unitRoundoff (x+y) z :=
  ⟨_,realizes I ha hb ho,
    (relative_profile I.format).bound (x,y)
      ⟨IEEECompletion.decode_representable I ha,IEEECompletion.decode_representable I hb,ho⟩⟩

theorem execution_mixed (I : Interchange) [I.Valid]
    {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (ho : |x+y| < I.format.overflowThreshold) :
    ∃ z, I.decode? (Software.binary I .add .nearestEven a b).value = some z ∧
      FP.MixedError I.format.unitRoundoff (I.format.minSubnormal/2) (x+y) z :=
  ⟨_,realizes I ha hb ho,(mixed_profile I.format).bound (x,y) ho⟩

theorem execution_tiny_exact (I : Interchange) [I.Valid]
    {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (ho : |x+y| < I.format.overflowThreshold) (ht : |x+y| < 2*I.format.minNormal) :
    I.decode? (Software.binary I .add .nearestEven a b).value = some (x+y) := by
  rw [realizes I ha hb ho]
  exact congrArg some (tiny_exact I.format
    (IEEECompletion.decode_representable I ha) (IEEECompletion.decode_representable I hb) ht)

theorem execution_zero_left (I : Interchange) [I.Valid]
    {a b : I.Word} {x : ℝ}
    (ha : I.decode? a = some 0) (hb : I.decode? b = some x) :
    I.decode? (Software.binary I .add .nearestEven a b).value = some x := by
  have hx := IEEECompletion.decode_representable I hb
  have ho : |0+x| < I.format.overflowThreshold := by
    simpa using IEEECompletion.strong_noOverflow I.format (Or.inr hx)
  rw [realizes I ha hb ho]
  exact congrArg some (by simpa [model] using I.format.roundFinite_exact hx)

theorem execution_zero_right (I : Interchange) [I.Valid]
    {a b : I.Word} {x : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some 0) :
    I.decode? (Software.binary I .add .nearestEven a b).value = some x := by
  have hx := IEEECompletion.decode_representable I ha
  have ho : |x+0| < I.format.overflowThreshold := by
    simpa using IEEECompletion.strong_noOverflow I.format (Or.inr hx)
  rw [realizes I ha hb ho]
  exact congrArg some (by simpa [model] using I.format.roundFinite_exact hx)

end FP.Adapters.IEEEAddition
