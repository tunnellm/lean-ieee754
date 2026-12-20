import FP.IEEE.Text.Special

/-! Shared ASCII rendering for interchange character conversions. -/
namespace FP.IEEE.Text

/-- Prepend a minus sign for a negative datum, including negative zero. -/
def renderSign (negative : Bool) (body : List Char) : List Char :=
  if negative then '-' :: body else body

theorem renderSign_sign (negative : Bool) (body : List Char)
    (hm : body.head? ≠ some '-') (hp : body.head? ≠ some '+') :
    Sign (renderSign negative body) negative body := by
  cases negative
  · exact .bare _ hm hp
  · exact .minus _

/-- Canonical unsigned decimal digits, most significant first. -/
def renderDecimalDigits (n : Nat) : List Char := Nat.toDigits 10 n

theorem renderDecimalDigits_ne_nil (n : Nat) : renderDecimalDigits n ≠ [] :=
  Nat.toDigits_ne_nil

theorem renderDecimalDigits_digits (n : Nat) : Digits .decimal (renderDecimalDigits n) := by
  intro c hc
  have h := Nat.isDigit_of_mem_toDigits (by decide : 0 < 10) (by decide : 10 ≤ 10) hc
  apply Or.inl
  change '0'.val ≤ c.val ∧ c.val ≤ '9'.val
  simpa [Char.isDigit, Char.le] using h

theorem renderDecimalDigits_value (n : Nat) : digitsValue .decimal (renderDecimalDigits n) = n := by
  unfold digitsValue
  have h (cs : List Char) (hd : Digits .decimal cs) (a : Nat) :
      cs.foldl (fun k c => k * Radix.decimal.base + digitValue c) a =
        Nat.ofDigitChars 10 cs a := by
    induction cs generalizing a with
    | nil => rfl
    | cons c cs ih =>
      have hdc := hd c (by simp)
      have hle : c.toNat ≤ '9'.toNat := ((show
        '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat by simpa [Digit] using hdc)).2
      simp only [List.foldl_cons, Radix.base, digitValue, if_pos hle, Nat.ofDigitChars_cons,
        Nat.mul_comm a 10]
      exact ih (fun d hm => hd d (by simp [hm])) _
  rw [h _ (renderDecimalDigits_digits n)]
  exact Nat.ofDigitChars_ten_toDigits

private theorem digit_head_ne {cs : List Char} (hd : Digits .decimal cs) {c : Char}
    (hc : ¬ Digit .decimal c) : cs.head? ≠ some c := by
  intro he
  exact hc (hd c (List.mem_of_head? he))

/-- A lowercase exponent marker followed by a decimal integer. -/
def renderExponent (marker : Char) (exponent : Int) : List Char :=
  marker :: renderSign (exponent < 0) (renderDecimalDigits exponent.natAbs)

theorem renderExponent_exponent (marker : Char) (exponent : Int) (hm : marker.toLower = marker) :
    Exponent marker (renderExponent marker exponent) exponent := by
  apply Exponent.marked _ _ _ hm
  let ds := renderDecimalDigits exponent.natAbs
  have hd := renderDecimalDigits_digits exponent.natAbs
  refine ⟨decide (exponent < 0), ds,
    renderSign_sign _ _ (digit_head_ne hd (by decide +kernel)) (digit_head_ne hd (by decide +kernel)),
    renderDecimalDigits_ne_nil _, hd, ?_⟩
  rw [renderDecimalDigits_value]
  cases exponent with
  | ofNat n => simp [signedInt]
  | negSucc n =>
    have hn : Int.negSucc n < 0 := by omega
    simp only [hn, decide_true, signedInt, if_true]
    exact neg_eq_iff_eq_neg.mpr (Int.neg_negSucc n).symm

/-- Lowercase special names, with an explicit decimal payload for each NaN. -/
def renderSpecial : Special → List Char
  | .infinity => "inf".toList
  | .nan signaling payload =>
    (if signaling then "snan" else "nan").toList ++ '(' :: (renderDecimalDigits payload ++ [')'])

theorem renderSpecial_body (v : Special) : SpecialBody (renderSpecial v) v := by
  have lower (p : Nat) : (renderDecimalDigits p).map Char.toLower = renderDecimalDigits p := by
    calc
      _ = (renderDecimalDigits p).map id := by
        apply List.map_congr_left
        intro c hc
        have hd := renderDecimalDigits_digits p c hc
        have h : c.toNat ≤ 57 := ((show
          '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat by simpa [Digit] using hd)).2
        unfold Char.toLower
        exact dif_neg (show ¬ ('A'.val ≤ c.val ∧ c.val ≤ 'Z'.val) by
          change ¬ (65 ≤ c.toNat ∧ c.toNat ≤ 90)
          omega)
      _ = _ := List.map_id _
  have suffix (p : Nat) :
      NaNSuffix ('(' :: (renderDecimalDigits p ++ [')'])) p := by
    simpa only [renderDecimalDigits_value] using
      NaNSuffix.parentheses _ (renderDecimalDigits_ne_nil p) (renderDecimalDigits_digits p)
  cases v with
  | infinity => exact .inf
  | nan signaling p =>
    cases signaling
    · change LowerSpecial ((['n', 'a', 'n'] ++ '(' :: (renderDecimalDigits p ++ [')'])).map
        Char.toLower) _
      simpa [lower] using LowerSpecial.nan _ p (suffix p)
    · change LowerSpecial ((['s', 'n', 'a', 'n'] ++ '(' :: (renderDecimalDigits p ++ [')'])).map
        Char.toLower) _
      simpa [lower] using LowerSpecial.snan _ p (suffix p)

/-- Signed special token in the shared grammar. -/
def renderSpecialString (negative : Bool) (v : Special) : String :=
  String.ofList (renderSign negative (renderSpecial v))

theorem renderSpecialString_grammar (negative : Bool) (v : Special) :
    Sign (renderSpecialString negative v).toList negative (renderSpecial v) ∧
      SpecialBody (renderSpecial v) v := by
  simp only [renderSpecialString, String.toList_ofList]
  refine ⟨renderSign_sign _ _ ?_ ?_, renderSpecial_body v⟩
  all_goals cases v with
    | infinity => decide +kernel
    | nan signaling p => cases signaling <;> simp [renderSpecial,
        show "nan".toList = ['n', 'a', 'n'] from rfl,
        show "snan".toList = ['s', 'n', 'a', 'n'] from rfl]

open Interchange Software

/-- Expanding the written payload and setting the quiet bit is the same as
quieting the full fraction. This applies to either text radix. -/
theorem quietFraction_renderedPayload (I : Interchange) [I.Valid]
    (f : BitVec I.format.fractionBits) :
    quietFraction I (BitVec.ofNat _ (I.payload f).toNat) = quietFraction I f := by
  let p := I.payload f
  have hp : p.toNat < 2 ^ I.format.fractionBits :=
    p.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have hpayload : I.payload (BitVec.ofNat I.format.fractionBits p.toNat) = p := by
    apply BitVec.eq_of_toNat_eq
    simp only [Interchange.payload, BitVec.extractLsb', Nat.shiftRight_zero,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt p.isLt]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hw := Valid.fraction_pos (I := I)
  by_cases hb : i < I.format.fractionBits - 1
  · have he : I.payload (quietFraction I (BitVec.ofNat _ p.toNat)) =
        I.payload (quietFraction I f) := by rw [quietFraction_payload, quietFraction_payload, hpayload]
    have hi' := congrArg (fun x : BitVec (I.format.fractionBits - 1) => x.getLsbD i) he
    simp only [Interchange.payload, BitVec.getLsbD_extractLsb', Nat.zero_add, hb, decide_true,
      Bool.true_and] at hi'
    exact hi'
  · have he : i = I.format.fractionBits - 1 := by omega
    subst i
    exact (quietFraction_quiet I _).trans (quietFraction_quiet I _).symm

/-- Quieting a fraction with its quiet bit already set preserves every bit. -/
theorem quietFraction_of_quiet (I : Interchange) [I.Valid]
    (f : BitVec I.format.fractionBits) (hq : I.quietBit f = true) : quietFraction I f = f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hw := Valid.fraction_pos (I := I)
  by_cases hb : i = I.format.fractionBits - 1
  · subst i
    exact (quietFraction_quiet I f).trans hq.symm
  · simp [quietFraction, BitVec.getLsbD_ofNat, Ne.symm hb]

end FP.IEEE.Text
