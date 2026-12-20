import FP.IEEE.Software.Arithmetic
import FP.IEEE.Spec.Remainder

/-! Execute same-format remainder using exact rational arithmetic and encoding. -/
set_option backward.isDefEq.respectTransparency false
namespace FP.IEEE.Software
open Interchange

private theorem finite_of_not_nan_not_infinite {I : Interchange} {d : Datum I}
    (hn : d.isNaN = false) (hi : d.isInfinite = false) : d.isFinite = true := by
  cases d <;> simp_all [Datum.isNaN, Datum.isInfinite, Datum.isFinite]

private theorem datum_value_ne_zero {I : Interchange} {d : Datum I}
    (hf : d.isFinite = true) (hz : d.isZero = false) : I.value d.encode ≠ 0 := by
  rw [Datum.encode, ← Fields.rationalValue_cast, Rat.cast_ne_zero]
  cases d with
  | subnormal s f hfrac =>
    have hn : f.toNat ≠ 0 := by
      intro h
      exact hfrac (BitVec.eq_of_toNat_eq (by simpa using h))
    cases s <;> simp [Datum.fields, Fields.rationalValue, hn] <;> positivity
  | normal s e f he _ =>
    have hp : (0 : ℚ) < 2 ^ I.format.fractionBits := by positivity
    have hfrac : (0 : ℚ) ≤ f.toNat := by positivity
    cases s <;> simp [Datum.fields, Fields.rationalValue, he] <;>
      exact ⟨by linarith, by positivity⟩
  | _ => simp_all [Datum.isFinite, Datum.isZero]

private theorem datum_value_representable (I : Interchange) [I.Valid] (d : Datum I)
    (hd : d.isFinite = true) : I.format.Representable (I.value d.encode) :=
  I.value_representable _ ((Fields.isFinite_pack _).mpr ((Datum.isFinite_iff d).mp hd))

private def remainderRat (x y : ℚ) : ℚ :=
  x - y * (roundInt .nearestEven (x / y) : ℚ)

private theorem remainderRat_cast (I : Interchange) (a b : Datum I) :
    (remainderRat a.fields.rationalValue b.fields.rationalValue : ℝ) =
      I.value a.encode - I.value b.encode * (roundEven (I.value a.encode / I.value b.encode) : ℝ) := by
  simp only [remainderRat, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, roundInt_even_equiv,
    Rat.cast_div, Fields.rationalValue_cast, Datum.encode]

private theorem remainderRat_representable (I : Interchange) [I.Valid] (a b : Datum I)
    (hn : (a.isNaN || b.isNaN) = false) (hi : (a.isInfinite || b.isZero) = false)
    (hb : b.isInfinite = false) :
    I.format.Representable (remainderRat a.fields.rationalValue b.fields.rationalValue : ℝ) := by
  rcases Bool.or_eq_false_iff.mp hn with ⟨han, hbn⟩
  rcases Bool.or_eq_false_iff.mp hi with ⟨hai, hbz⟩
  have hbf := finite_of_not_nan_not_infinite hbn hb
  rw [remainderRat_cast]
  exact Spec.remainder_representable I.format
    (datum_value_representable I a (finite_of_not_nan_not_infinite han hai))
    (datum_value_representable I b hbf) (datum_value_ne_zero hbf hbz)
    (Spec.nearestEvenQuotient_roundEven _)

/-- The integer quotient always uses nearest-even. The residual is encoded
exactly, so no active rounding direction is needed. -/
def remainder (I : Interchange) [I.Valid] (a b : I.Word) : Result I.Word :=
  let da := Datum.decode I a
  let db := Datum.decode I b
  if hn : da.isNaN || db.isNaN then nanResult I [da, db]
  else if hi : da.isInfinite || db.isZero then invalidResult I
  else if hb : db.isInfinite then Result.pure a
  else
    Result.pure (encodeFinite I (remainderRat da.fields.rationalValue db.fields.rationalValue)
      da.fields.negative
      (remainderRat_representable I da db (Bool.eq_false_iff.mpr hn)
        (Bool.eq_false_iff.mpr hi) (Bool.eq_false_iff.mpr hb)))

/-- Complete result-word and local flag refinement for every input encoding
of any valid binary interchange format, including binary32 and binary64. -/
theorem remainder_spec (I : Interchange) [I.Valid] (a b : I.Word) :
    Spec.Remainder I a b (remainder I a b) := by
  unfold Spec.Remainder remainder
  dsimp only
  split_ifs with hn hi hb
  · exact nanResult_spec I _
  · exact invalidResult_spec I
  · exact ⟨rfl, rfl⟩
  · let da := Datum.decode I a
    let db := Datum.decode I b
    have hbf := finite_of_not_nan_not_infinite
      (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hn)).2
      (Bool.eq_false_iff.mpr hb)
    have hbz := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hi)).2
    have hb0 : I.value b ≠ 0 := by
      simpa only [Datum.encode_decode] using datum_value_ne_zero hbf hbz
    have hsign : da.fields.negative = I.negative a := by simp [da, Datum.decode]
    have hcast := remainderRat_cast I da db
    simp only [da, db, Datum.encode_decode] at hcast
    obtain ⟨hv, hs⟩ := encodeFinite_spec I
      (remainderRat da.fields.rationalValue db.fields.rationalValue) da.fields.negative
      (remainderRat_representable I da db (Bool.eq_false_iff.mpr hn)
        (Bool.eq_false_iff.mpr hi) (Bool.eq_false_iff.mpr hb))
    rw [hcast] at hv
    rw [valueSign_cast, hcast] at hs
    exact ⟨hb0, roundEven (I.value a / I.value b), Spec.nearestEvenQuotient_roundEven _,
      hv, hs.trans (congrArg (Spec.realSign _) hsign), rfl⟩

/-- Only invalid can be raised. A quiet NaN suppresses the operand-domain
invalid case, while any signaling NaN raises invalid on its own. -/
theorem remainder_flags (I : Interchange) [I.Valid] (a b : I.Word) (e : Exception) :
    (remainder I a b).flags e =
      ((e == .invalid) &&
        (let da := Datum.decode I a
         let db := Datum.decode I b
         if da.isNaN || db.isNaN then da.isSignaling || db.isSignaling
         else da.isInfinite || db.isZero)) := by
  unfold remainder
  dsimp only
  split_ifs <;> cases e <;>
    simp_all [nanResult, propagateNaN, invalidResult, Result.pure, Flags.empty, Flags.singleton]

end FP.IEEE.Software
