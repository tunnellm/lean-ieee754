import FP.IEEE.Text.Rendering
import FP.IEEE.Software.DecimalRounding

/-! Conversion of interchange words to signed decimal character sequences. -/
namespace FP.IEEE.Software
open Interchange Text

/-- Write the significand as integer digits, followed by its decimal scale. -/
def renderFiniteDecimal (negative : Bool) (r : RoundedDecimal) : String :=
  String.ofList (renderSign negative
    (renderDecimalDigits r.coefficient ++ renderExponent 'e' r.scale))

theorem renderFiniteDecimal_grammar (negative : Bool) (r : RoundedDecimal) :
    DecimalGrammar (renderFiniteDecimal negative r) negative (.finite r.coefficient r.scale) := by
  let ds := renderDecimalDigits r.coefficient
  let es := renderExponent 'e' r.scale
  have hd := renderDecimalDigits_digits r.coefficient
  have hn : ds ≠ [] := renderDecimalDigits_ne_nil r.coefficient
  have head_ne (c : Char) (hc : ¬ Digit .decimal c) : (ds ++ es).head? ≠ some c := by
    have hhead : (ds ++ es).head? = ds.head? := by
      cases hds : ds with
      | nil => exact (hn hds).elim
      | cons => rfl
    rw [hhead]
    exact fun h => hc (hd c (List.mem_of_head? h))
  refine ⟨ds ++ es, ?_, .finite _ _ _ ?_⟩
  · simpa only [renderFiniteDecimal, String.toList_ofList] using
      renderSign_sign negative (ds ++ es) (head_ne '-' (by decide +kernel))
        (head_ne '+' (by decide +kernel))
  · refine ⟨⟨digitsValue .decimal ds, 0⟩, es, r.scale, ?_,
      .present _ _ (renderExponent_exponent 'e' _ rfl), ?_, by simp⟩
    · exact .integer ds es hd hn (by change ¬ Digit .decimal 'e'; decide +kernel)
        (by change some 'e' ≠ some '.'; decide +kernel)
    · exact (renderDecimalDigits_value _).symm

/-- Convert an exact rational with an explicit sign for zero. Only a change
in value raises a flag, since text has unbounded exponent range. -/
def formatFiniteDecimal (mode : RoundingMode) (places : Nat) (negative : Bool)
    (q : ℚ) : Result String :=
  let r := roundSignificantDecimal mode places q
  ⟨renderFiniteDecimal negative r,
    fun e => decide (e = .inexact) && decide (decimalRational negative r.coefficient r.scale ≠ q)⟩

theorem formatFiniteDecimal_spec (mode : RoundingMode) (places : Nat) (negative : Bool)
    (q : ℚ) (hs : q ≠ 0 → negative = decide (q < 0)) :
    let scale := decimalRoundingScale places q
    let r := roundSignificantDecimal mode places q
    let out := formatFiniteDecimal mode places negative q
    DecimalGrammar out.value negative (.finite r.coefficient r.scale) ∧
      decimalRational negative r.coefficient r.scale =
        (roundInt mode (q / (10 : ℚ) ^ scale) : ℚ) * (10 : ℚ) ^ scale ∧
      (∀ e, out.flags e =
        (decide (e = .inexact) && decide (decimalRational negative r.coefficient r.scale ≠ q))) := by
  refine ⟨renderFiniteDecimal_grammar _ _, ?_, fun _ => rfl⟩
  by_cases hq : q = 0
  · simp [hq, roundSignificantDecimal]
  · rw [hs hq]
    exact roundSignificantDecimal_value mode places q

private def formatDecimalDatum {I : Interchange} (mode : RoundingMode) (places : Nat)
    (d : Datum I) : Result String :=
  match d with
  | .infinity s => .pure (renderSpecialString s .infinity)
  | .quietNaN s f .. => .pure (renderSpecialString s (.nan false (I.payload f).toNat))
  | .signalingNaN s f .. => .pure (renderSpecialString s (.nan true (I.payload f).toNat))
  | _ => formatFiniteDecimal mode places d.fields.negative d.fields.rationalValue

/-- Format using the requested significant digits and rounding mode. A zero
digit request uses one digit. NaN text includes the payload and retains the
sign and kind, so formatting a signaling NaN raises no local exception. -/
def formatDecimal (I : Interchange) (mode : RoundingMode) (digits : Nat) (w : I.Word) :
    Result String :=
  formatDecimalDatum mode (digits - 1) (Datum.decode I w)

abbrev formatDecimal32 := formatDecimal fp32
abbrev formatDecimal64 := formatDecimal fp64

theorem formatDecimal_of_finite (I : Interchange) (mode : RoundingMode) (digits : Nat)
    (w : I.Word) (q : ℚ) (h : (Datum.decode I w).toRat? = some q) :
    formatDecimal I mode digits w = formatFiniteDecimal mode (digits - 1) (I.negative w) q := by
  have hs : (Datum.decode I w).fields.negative = I.negative w := by
    simp [Datum.decode]
  unfold formatDecimal
  generalize Datum.decode I w = d at h hs ⊢
  cases d <;> simp_all [Datum.toRat?, Datum.isFinite, formatDecimalDatum]

theorem formatDecimal_finite_sign (I : Interchange) (w : I.Word) (q : ℚ)
    (h : (Datum.decode I w).toRat? = some q) (hq : q ≠ 0) :
    I.negative w = decide (q < 0) := by
  have hf : (Datum.decode I w).isFinite = true := by
    simpa [h] using (Datum.toRat?_isSome (d := Datum.decode I w)).symm
  rw [Datum.toRat?, if_pos hf, Option.some.injEq] at h
  subst q
  have hs : (Datum.decode I w).fields.negative = I.negative w := by simp [Datum.decode]
  rw [← hs]
  generalize (Datum.decode I w).fields = f at hq ⊢
  let v : ℚ := ((if f.exponent = 0 then f.fraction.toNat else
      2 ^ I.format.fractionBits + f.fraction.toNat : ℕ) : ℚ) *
      (2 : ℚ) ^ ((if f.exponent = 0 then I.format.emin else
        (f.exponent.toNat : ℤ) - I.bias) - I.format.fractionBits)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have he : f.rationalValue = if f.negative then -v else v := by
    cases hs : f.negative <;> simp only [Fields.rationalValue, hs, Bool.false_eq_true, if_false,
      if_true, one_mul, neg_mul, v]
  rw [he] at hq ⊢
  cases f.negative
  · simp [not_lt.mpr hv]
  · have hp : 0 < v := hv.lt_of_ne (fun hn => hq (by simp [← hn]))
    simp [hp]

/-- The formatted word has a checked grammar, the exact decimal value selected
by the stated mode, and only the inexact flag if that value differs. -/
theorem formatDecimal_finite_spec (I : Interchange) (mode : RoundingMode) (digits : Nat)
    (w : I.Word) (q : ℚ) (h : (Datum.decode I w).toRat? = some q) :
    let places := digits - 1
    let scale := decimalRoundingScale places q
    let r := roundSignificantDecimal mode places q
    let out := formatDecimal I mode digits w
    DecimalGrammar out.value (I.negative w) (.finite r.coefficient r.scale) ∧
      decimalRational (I.negative w) r.coefficient r.scale =
        (roundInt mode (q / (10 : ℚ) ^ scale) : ℚ) * (10 : ℚ) ^ scale ∧
      (∀ e, out.flags e = (decide (e = .inexact) &&
        decide (decimalRational (I.negative w) r.coefficient r.scale ≠ q))) := by
  dsimp only
  rw [formatDecimal_of_finite I mode digits w q h]
  exact formatFiniteDecimal_spec mode _ _ _ (formatDecimal_finite_sign I w q h)

/-- The actual significand characters of a nonzero result have the requested
length. An explicit scale always follows those characters. -/
theorem formatDecimal_digits (I : Interchange) (mode : RoundingMode) (digits : Nat)
    (w : I.Word) (q : ℚ) (h : (Datum.decode I w).toRat? = some q) (hq : q ≠ 0) :
    let r := roundSignificantDecimal mode (digits - 1) q
    let ds := renderDecimalDigits r.coefficient
    ds.length = max 1 digits ∧ (formatDecimal I mode digits w).value.toList =
      renderSign (I.negative w) (ds ++ renderExponent 'e' r.scale) := by
  let r := roundSignificantDecimal mode (digits - 1) q
  obtain ⟨hl, hu⟩ := roundSignificantDecimal_coefficient mode (digits - 1) hq
  have he : digits - 1 + 1 = max 1 digits := by omega
  have hi : (Nat.toDigits 10 r.coefficient).length ≤ digits - 1 + 1 :=
    (Nat.length_toDigits_le_iff (by decide) (by omega)).mpr hu
  have hlo : digits - 1 < (Nat.toDigits 10 r.coefficient).length := by
    by_contra! hh
    have hp : 0 < digits - 1 := Nat.length_toDigits_pos.trans_le hh
    exact (not_lt_of_ge hl) ((Nat.length_toDigits_le_iff (by decide) hp).mp hh)
  refine ⟨by change (Nat.toDigits 10 r.coefficient).length = _; omega, ?_⟩
  rw [formatDecimal_of_finite I mode digits w q h]
  simp [formatFiniteDecimal, renderFiniteDecimal]

theorem formatDecimal_zero {I : Interchange} [I.Valid] (mode : RoundingMode) (digits : Nat)
    (negative : Bool) :
    formatDecimal I mode digits (Datum.zero negative).encode =
      Result.pure (renderFiniteDecimal negative ⟨0, 0⟩) := by
  rw [formatDecimal_of_finite I mode digits _ 0 (by simp)]
  simp [formatFiniteDecimal, roundSignificantDecimal, Datum.encode, Datum.fields, Result.pure]
  rfl

theorem formatDecimal_infinity {I : Interchange} [I.Valid] (mode : RoundingMode) (digits : Nat)
    (negative : Bool) :
    formatDecimal I mode digits (Datum.infinity negative).encode =
      Result.pure (renderSpecialString negative .infinity) := by
  simp [formatDecimal, formatDecimalDatum]

theorem formatDecimal_quietNaN {I : Interchange} [I.Valid] (mode : RoundingMode) (digits : Nat)
    (negative : Bool) (f : BitVec I.format.fractionBits) (hn : f ≠ 0#I.format.fractionBits)
    (hq : I.quietBit f = true) :
    formatDecimal I mode digits (Datum.quietNaN negative f hn hq).encode =
      Result.pure (renderSpecialString negative (.nan false (I.payload f).toNat)) := by
  simp [formatDecimal, formatDecimalDatum]

theorem formatDecimal_signalingNaN {I : Interchange} [I.Valid] (mode : RoundingMode) (digits : Nat)
    (negative : Bool) (f : BitVec I.format.fractionBits) (hn : f ≠ 0#I.format.fractionBits)
    (hs : I.quietBit f = false) :
    formatDecimal I mode digits (Datum.signalingNaN negative f hn hs).encode =
      Result.pure (renderSpecialString negative (.nan true (I.payload f).toNat)) := by
  simp [formatDecimal, formatDecimalDatum]

theorem renderSpecialString_decimalGrammar (negative : Bool) (v : Special) :
    DecimalGrammar (renderSpecialString negative v) negative (.special v) :=
  ⟨_, (renderSpecialString_grammar negative v).1, .special _ _ (renderSpecial_body v)⟩

end FP.IEEE.Software
