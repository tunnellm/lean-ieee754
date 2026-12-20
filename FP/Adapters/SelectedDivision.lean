import FP.Adapters.SelectedBinary
import FP.IEEE.Software.Division
import FP.IEEE.Software.Sqrt

noncomputable section
namespace FP.Adapters.Selected
open FP.IEEE Interchange NumericalAdapters ModeProfile

variable (I : Interchange) [I.Valid] (m : Mode)

/-- The divisor guard is on the decoded stored operand. -/
def div : Site I m (PairRep I.decode?) Providers.Spec.div (fun x => x.2 ≠ 0)
    (fun s => Spec.Division I I I (toIEEE m) s.1 s.2) where
  run s := Software.div I (toIEEE m) s.1 s.2
  correct s := Software.div_spec I (toIEEE m) s.1 s.2
  finite := by
    rintro ⟨a,b⟩ ⟨x,y⟩ ⟨ha,hb⟩ hy ho
    obtain ⟨q,hq,rfl⟩ := rational I ha
    obtain ⟨r,hr,rfl⟩ := rational I hb
    have hn : r ≠ 0 := by
      change (r : ℝ) ≠ 0 at hy
      exact_mod_cast hy
    dsimp only [Software.div, Providers.Spec.div] at ho ⊢
    rw [Software.mixedDiv_finite I I I (toIEEE m) a b q r hq hr hn]
    have hs := Software.roundWithMode_spec I (toIEEE m) (q/r)
      ((Datum.decode I a).fields.negative ^^ (Datum.decode I b).fields.negative)
    rw [Rat.cast_div] at hs
    exact hs.finite ho

theorem sqrt_finite {a : I.Word} {x : ℝ} (ha : I.decode? a = some x) (hx : 0 ≤ x)
    (ho : InRange I.format m (Real.sqrt x)) :
    I.decode? (Software.sqrt I (toIEEE m) a).value = some (round I.format m (Real.sqrt x)) := by
  have hv : I.value a = x := by
    unfold Interchange.decode? at ha
    split at ha
    · exact Option.some.inj ha
    · contradiction
  obtain ⟨q,hq,hcast⟩ := rational I ha
  have hf : (Datum.decode I a).isFinite = true := by rw [← Datum.toRat?_isSome, hq]; rfl
  have hclass : (Datum.decode I a).isNaN = false ∧ (Datum.decode I a).isInfinite = false := by
    cases h : Datum.decode I a <;> rw [h] at hf <;> first | contradiction | exact ⟨rfl,rfl⟩
  have hs := Software.sqrt_spec I (toIEEE m) a
  unfold Spec.Sqrt at hs
  simp only [hclass.1, hclass.2, Bool.false_eq_true, if_false] at hs
  by_cases hz : (Datum.decode I a).isZero = true
  · simp only [hz, if_true] at hs
    have hx0 : x = 0 := by
      have hq0 : (Datum.decode I a).toRat? = some 0 := by
        cases hd : Datum.decode I a <;> rw [hd] at hz <;> first | contradiction | simp
      rw [← hcast, Option.some.inj (hq.symm.trans hq0), Rat.cast_zero]
    have hp := Datum.toRat?_decode I (Software.sqrt I (toIEEE m) a).value
    rw [hs.1, Datum.toRat?_zero] at hp
    simpa [hx0] using hp.symm
  · simp only [hz, if_false, hv, not_lt.mpr hx] at hs
    exact hs.finite ho

def sqrt : Site I m (ScalarRep I.decode?) Real.sqrt (fun x => 0 ≤ x)
    (Spec.Sqrt I I (toIEEE m)) where
  run := Software.sqrt I (toIEEE m)
  correct := Software.sqrt_spec I (toIEEE m)
  finite _ _ := sqrt_finite I m

end FP.Adapters.Selected
