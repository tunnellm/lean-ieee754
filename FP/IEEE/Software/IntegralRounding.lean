import FP.IEEE.Software.Arithmetic
import FP.IEEE.Software.WordRounding
import FP.IEEE.Spec.IntegralRounding

/-! Executable integral rounding from and to the same binary interchange word. -/
set_option backward.isDefEq.respectTransparency false
namespace FP.IEEE

/-- Exponent range used to store the selected integer. Both supported
interchange formats contain the lattice of integer significands at exponent zero. -/
class Interchange.IntegralRange (I : Interchange) : Prop where
  fractionBits_le_emax : (I.format.fractionBits : ℤ) ≤ I.format.emax

instance : fp32.IntegralRange := ⟨by decide⟩
instance : fp64.IntegralRange := ⟨by decide⟩

namespace Software
open Interchange

/-- Select an integer from an exact finite rational, and record whether its
value changed. Integer destinations can apply their own range policy afterward. -/
def roundIntWithInexact (mode : RoundingMode) (q : ℚ) : ℤ × Bool :=
  let n := roundInt mode q
  (n, decide ((n : ℚ) ≠ q))

theorem roundIntWithInexact_spec (mode : RoundingMode) (q : ℚ) :
    let x := (q : ℝ)
    let p := roundIntWithInexact mode q
    p.1 = Spec.roundInteger mode x ∧ (p.2 = true ↔ (p.1 : ℝ) ≠ x) := by
  dsimp only [roundIntWithInexact]
  refine ⟨roundInt_cast mode q, ?_⟩
  have h : ((roundInt mode q : ℚ) : ℝ) = (q : ℝ) ↔ (roundInt mode q : ℚ) = q :=
    Rat.cast_inj
  simpa only [decide_eq_true_eq, Rat.cast_intCast] using not_congr h.symm

private theorem finite_of_not_nan_not_infinite {I : Interchange} {d : Datum I}
    (hn : d.isNaN = false) (hi : d.isInfinite = false) : d.isFinite = true := by
  cases d <;> simp_all [Datum.isNaN, Datum.isInfinite, Datum.isFinite]

private theorem selected_representable (I : Interchange) [I.Valid] [I.IntegralRange]
    (mode : RoundingMode) (d : Datum I) (hd : d.isFinite = true) :
    I.format.Representable ((roundIntWithInexact mode d.fields.rationalValue).1 : ℝ) := by
  rw [(roundIntWithInexact_spec mode d.fields.rationalValue).1, Fields.rationalValue_cast]
  exact Spec.roundInteger_representable I.format IntegralRange.fractionBits_le_emax mode
    (I.value_representable _ ((Fields.isFinite_pack _).mpr ((Datum.isFinite_iff d).mp hd)))

private def roundIntegral (I : Interchange) [I.Valid] [I.IntegralRange]
    (reportInexact : Bool) (mode : RoundingMode) (a : I.Word) : Result I.Word :=
  let d := Datum.decode I a
  if hn : d.isNaN then nanResult I [d]
  else if hi : d.isInfinite then Result.pure a
  else
    let p := roundIntWithInexact mode d.fields.rationalValue
    have hd := finite_of_not_nan_not_infinite (Bool.eq_false_iff.mpr hn) (Bool.eq_false_iff.mpr hi)
    have hp : I.format.Representable ((p.1 : ℚ) : ℝ) := by
      simpa only [Rat.cast_intCast] using selected_representable I mode d hd
    let w := if p.2 then
      encodeFinite I (p.1 : ℚ) (I.negative a) hp
      else a
    ⟨w, fun e => (e == .inexact) && reportInexact && p.2⟩

/-- Integral rounding in an explicit direction. Fractional operands do not
raise inexact. A signaling NaN still raises invalid. -/
def roundToIntegral (I : Interchange) [I.Valid] [I.IntegralRange]
    (mode : RoundingMode) (a : I.Word) : Result I.Word :=
  roundIntegral I false mode a

/-- Integral rounding in the active direction, reporting inexact precisely
when a finite operand differs from the returned integer. Use with `Env.run`. -/
def roundToIntegralExact (I : Interchange) [I.Valid] [I.IntegralRange]
    (mode : RoundingMode) (a : I.Word) : Result I.Word :=
  roundIntegral I true mode a

abbrev roundToIntegralTiesToEven (I : Interchange) [I.Valid] [I.IntegralRange] :=
  roundToIntegral I .nearestEven

abbrev roundToIntegralTiesToAway (I : Interchange) [I.Valid] [I.IntegralRange] :=
  roundToIntegral I .nearestAway

abbrev roundToIntegralTowardZero (I : Interchange) [I.Valid] [I.IntegralRange] :=
  roundToIntegral I .towardZero

abbrev roundToIntegralTowardPositive (I : Interchange) [I.Valid] [I.IntegralRange] :=
  roundToIntegral I .towardPositive

abbrev roundToIntegralTowardNegative (I : Interchange) [I.Valid] [I.IntegralRange] :=
  roundToIntegral I .towardNegative

private theorem input_sign (I : Interchange) (a : I.Word) :
    Spec.realSign (I.value a) (I.negative a) = I.negative a := by
  have hm : 0 ≤ (I.mantissa a : ℝ) * (2 : ℝ) ^ I.scaleExponent a := by positivity
  cases h : I.negative a
  · simp [Interchange.value, Spec.realSign, h, not_lt.mpr hm]
  · rcases hm.eq_or_lt with he | hl
    · simp [Interchange.value, Spec.realSign, h, ← he]
    · simp [Interchange.value, Spec.realSign, h, hl, hl.ne']

private theorem roundIntegral_spec (I : Interchange) [I.Valid] [I.IntegralRange]
    (reportInexact : Bool) (mode : RoundingMode) (a : I.Word) :
    Spec.IntegralRounding I reportInexact mode a (roundIntegral I reportInexact mode a) := by
  let d := Datum.decode I a
  have hencode : d.encode = a := Datum.encode_decode I a
  have hcast : (d.fields.rationalValue : ℝ) = I.value a := by
    rw [Fields.rationalValue_cast, ← Datum.encode, hencode]
  by_cases hn : (Datum.decode I a).isNaN = true
  · simpa only [Spec.IntegralRounding, roundIntegral, hn, if_true, dite_true] using
      nanResult_spec I [d]
  by_cases hi : (Datum.decode I a).isInfinite = true
  · simp [Spec.IntegralRounding, roundIntegral, hn, hi, Result.pure]
  · simp only [Spec.IntegralRounding, roundIntegral, hn, hi]
    have hd : d.isFinite = true :=
      finite_of_not_nan_not_infinite (Bool.eq_false_iff.mpr hn) (Bool.eq_false_iff.mpr hi)
    have hf : I.IsFinite a := by
      rw [← hencode, Datum.encode, Fields.isFinite_pack]
      exact (Datum.isFinite_iff d).mp hd
    let p := roundIntWithInexact mode d.fields.rationalValue
    have ⟨hp, hdiff⟩ := roundIntWithInexact_spec mode d.fields.rationalValue
    rw [hcast] at hp hdiff
    change p.1 = _ at hp
    change (p.2 = true ↔ (p.1 : ℝ) ≠ I.value a) at hdiff
    have hw : I.format.Representable ((p.1 : ℚ) : ℝ) := by
      simpa only [Rat.cast_intCast] using selected_representable I mode d hd
    unfold Spec.FiniteIntegralRounding
    dsimp only
    rw [← hp]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change I.decode? (if p.2 then encodeFinite I (p.1 : ℚ) (I.negative a) hw else a) = _
      split_ifs with hc
      · simpa only [Rat.cast_intCast] using (encodeFinite_spec I _ _ hw).1
      · have he : (p.1 : ℝ) = I.value a := Classical.not_not.mp (mt hdiff.mpr hc)
        rw [he, I.decode?_eq a hf]
    · change I.negative (if p.2 then encodeFinite I (p.1 : ℚ) (I.negative a) hw else a) = _
      split_ifs with hc
      · simpa only [valueSign_cast, Rat.cast_intCast] using (encodeFinite_spec I _ _ hw).2
      · have he : (p.1 : ℝ) = I.value a := Classical.not_not.mp (mt hdiff.mpr hc)
        rw [he, input_sign]
    · change (p.1 : ℝ) = I.value a →
        (if p.2 then encodeFinite I (p.1 : ℚ) (I.negative a) hw else a) = a
      intro he
      exact if_neg (mt hdiff.mp (not_not_intro he))
    · change ((Exception.inexact == .inexact) && reportInexact && p.2) = true ↔ _
      simp only [BEq.rfl, Bool.true_and, Bool.and_eq_true, hdiff]
    · intro e he
      cases e <;> simp_all

/-- All five named operations refine the real integer selection contract
with suppressed inexact reporting. -/
theorem roundToIntegral_spec (I : Interchange) [I.Valid] [I.IntegralRange]
    (mode : RoundingMode) (a : I.Word) :
    Spec.IntegralRounding I false mode a (roundToIntegral I mode a) :=
  roundIntegral_spec I false mode a

/-- Exact reporting refines the same selection with the active direction. -/
theorem roundToIntegralExact_spec (I : Interchange) [I.Valid] [I.IntegralRange]
    (mode : RoundingMode) (a : I.Word) :
    Spec.IntegralRounding I true mode a (roundToIntegralExact I mode a) :=
  roundIntegral_spec I true mode a

theorem roundToIntegralExact_value (I : Interchange) [I.Valid] [I.IntegralRange]
    (mode : RoundingMode) (a : I.Word) :
    (roundToIntegralExact I mode a).value = (roundToIntegral I mode a).value := by
  unfold roundToIntegralExact roundToIntegral roundIntegral
  dsimp only
  split_ifs <;> rfl



/-- A finite operand whose selected integer is zero returns the zero word
with the operand sign, including at a halfway tie. -/
theorem roundToIntegral_zero_word (I : Interchange) [I.Valid] [I.IntegralRange]
    (mode : RoundingMode) (a : I.Word) (hf : (Datum.decode I a).isFinite = true)
    (hz : Spec.roundInteger mode (I.value a) = 0) :
    (roundToIntegral I mode a).value = (Datum.zero (I.negative a)).encode := by
  have hn : (Datum.decode I a).isNaN = false := by
    generalize Datum.decode I a = d at hf ⊢
    cases d <;> simp_all [Datum.isFinite, Datum.isNaN]
  have hi : (Datum.decode I a).isInfinite = false := by
    generalize Datum.decode I a = d at hf ⊢
    cases d <;> simp_all [Datum.isFinite, Datum.isInfinite]
  have h := roundToIntegral_spec I mode a
  simp only [Spec.IntegralRounding, hn, hi, Bool.false_eq_true, if_false,
    Spec.FiniteIntegralRounding, hz, Int.cast_zero, Spec.realSign, if_true] at h
  apply finite_word h.1
  · rw [← Datum.toRat?_cast]
    simp
  · simpa [Datum.encode, Datum.fields] using h.2.1

/-- NaN operands return the same encoding in both reporting profiles, with
only the quiet bit set. -/
theorem roundToIntegral_nan_word (I : Interchange) [I.Valid] [I.IntegralRange]
    (mode : RoundingMode) (a : I.Word) (h : (Datum.decode I a).isNaN = true) :
    (roundToIntegral I mode a).value =
      (makeQuietNaN I (I.negative a) (Datum.decode I a).fields.fraction).encode := by
  have hs : (Datum.decode I a).fields.negative = I.negative a := by simp [Datum.decode]
  rw [← hs]
  simp only [roundToIntegral, roundIntegral, h, dite_true]
  generalize Datum.decode I a = d at h ⊢
  cases d <;> simp_all [Datum.isNaN, Datum.isSignaling, nanResult, selectNaN, propagateNaN]

/-- The named operations use their specified direction and preserve the
environment's active direction while accumulating flags. -/
theorem roundToIntegral_run (I : Interchange) [I.Valid] [I.IntegralRange]
    (env : Env) (mode : RoundingMode) (a : I.Word) :
    let r := env.run (fun _ => roundToIntegral I mode a)
    Spec.IntegralRounding I false mode a (roundToIntegral I mode a) ∧
      r.1 = (roundToIntegral I mode a).value ∧ r.2.mode = env.mode ∧
      ∀ e, r.2.flags e = (env.flags e || (roundToIntegral I mode a).flags e) := by
  exact ⟨roundToIntegral_spec I _ _, rfl, rfl, fun _ => rfl⟩

/-- The exact operation obtains its mode from the environment and combines
its local flags with incoming flags. -/
theorem roundToIntegralExact_run (I : Interchange) [I.Valid] [I.IntegralRange]
    (env : Env) (a : I.Word) :
    let r := env.run (fun m => roundToIntegralExact I m a)
    Spec.IntegralRounding I true env.mode a (roundToIntegralExact I env.mode a) ∧
      r.1 = (roundToIntegral I env.mode a).value ∧
      r.2.mode = env.mode ∧
      ∀ e, r.2.flags e = (env.flags e || (roundToIntegralExact I env.mode a).flags e) := by
  exact ⟨roundToIntegralExact_spec I _ _, roundToIntegralExact_value I _ _, rfl, fun _ => rfl⟩

end Software
end FP.IEEE
