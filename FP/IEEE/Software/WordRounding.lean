import FP.IEEE.Software.TotalOrder
import FP.IEEE.Software.NeighborSigns
import FP.IEEE.Software.Exactness

/-! Uniqueness and signed-zero delivery for exact-real rounding. -/
namespace FP.IEEE.Software
open Interchange
variable {I : Interchange} [I.Valid] {a b : I.Word}

theorem finite_word {x : ℝ} (ha : I.decode? a = some x) (hb : I.decode? b = some x)
    (hs : I.negative a = I.negative b) : a = b := by
  rw [← Datum.toRat?_decode] at ha hb
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨q,hq,he⟩ := Option.map_eq_some_iff.mp hb
  have eq : q = p := by exact_mod_cast he
  subst q
  apply totalOrder_antisymm
  · rw [totalOrder_finite I a b p p hp hq, hs]
    cases I.negative b <;> simp
  · rw [totalOrder_finite I b a p p hq hp, hs]
    cases I.negative b <;> simp

variable {r t : Result I.Word} {m : RoundingMode}

theorem rounded_word {x : ℝ} {z : Bool} (h : Spec.Rounding I m x z r)
    (k : Spec.Rounding I m x z t) : r.value = t.value := by
  have hs := h.sign.trans k.sign.symm
  by_cases ho : Spec.OverflowWithMode I.format m x
  · by_cases hi : Spec.OverflowToInfinity m (Spec.realSign x z)
    · simpa using congrArg Datum.encode
        ((h.overflow_infinite ho hi).trans (k.overflow_infinite ho hi).symm)
    · exact finite_word (h.overflow_finite ho hi) (k.overflow_finite ho hi) hs
  · exact finite_word (h.finite ho) (k.finite ho) hs

theorem rounding_unique {x : ℝ} {z : Bool} (h : Spec.Rounding I m x z r)
    (k : Spec.Rounding I m x z t) : r = t := by
  have hw := rounded_word h k
  have hf : r.flags = t.flags := by
    funext e
    cases e with
    | invalid => exact h.flags.invalid.trans k.flags.invalid.symm
    | divideByZero => exact h.flags.divideByZero.trans k.flags.divideByZero.symm
    | overflow => exact Bool.eq_iff_iff.mpr (h.flags.overflow.trans k.flags.overflow.symm)
    | inexact => exact Bool.eq_iff_iff.mpr (h.flags.inexact.trans k.flags.inexact.symm)
    | underflow => exact Bool.eq_iff_iff.mpr (h.flags.underflow.trans k.flags.underflow.symm)
  cases r
  cases t
  congr

theorem rounded_zero_word {q : ℚ} {s : Bool}
    (h : I.decode? (roundWithMode I m q s).value = some 0) :
    (roundWithMode I m q s).value = (Datum.zero (Spec.realSign (q : ℝ) s)).encode :=
  (zero_word_of_decode _ _ h).trans (by rw [rounded_zero_sign _ _ _ _ h])

theorem exact_zero (s : Bool) :
    roundWithMode I m 0 s = Result.pure (Datum.zero s).encode := by
  obtain ⟨hv,hf⟩ := roundWithMode_exact I m 0 s (by simpa using I.format.representable_zero)
  rw [Rat.cast_zero] at hv
  have he := rounded_zero_word hv
  simp [Spec.realSign] at he
  generalize roundWithMode I m 0 s = r at he hf ⊢
  cases r
  congr

end FP.IEEE.Software
