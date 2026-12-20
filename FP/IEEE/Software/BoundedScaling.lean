import FP.IEEE.Software.Exponent
import FP.IEEE.Software.WordRounding
import FP.IEEE.Spec.RoundingOverflow

/-! Same-format scaleB with bounded work for large signed scale factors. -/
namespace FP.IEEE.Software
open Interchange

/-- Beyond this magnitude every nonzero finite source either overflows or
lies strictly below half the least subnormal after the exact scale. -/
def scaleLimit (F : Format) : ℤ := F.emax - F.emin + F.fractionBits + 2

private def tinyCoefficient (mode : RoundingMode) (negative : Bool) : ℕ :=
  match mode with
  | .towardPositive => if negative then 0 else 1
  | .towardNegative => if negative then 1 else 0
  | _ => 0

/-- Default delivery strictly below half the least subnormal, for a nonzero
exact input. Directed rounding away from zero delivers the least subnormal
with the input sign. The remaining cases deliver signed zero. -/
def deepUnderflowResult (I : Interchange) (mode : RoundingMode) (negative : Bool) : Result I.Word :=
  ⟨(⟨negative, 0, BitVec.ofNat I.format.fractionBits
      (tinyCoefficient mode negative)⟩ : Fields I).pack,
    Flags.union (Flags.singleton .underflow) (Flags.singleton .inexact)⟩



private theorem valueSign_fields {I : Interchange} (f : Fields I) :
    valueSign f.rationalValue f.negative = f.negative := by
  by_cases h : f.rationalValue = 0
  · simp [valueSign, h]
  let a : ℚ := ((if f.exponent = 0 then f.fraction.toNat else
    2 ^ I.format.fractionBits + f.fraction.toNat : ℕ) : ℚ)
  let b : ℚ := (2 : ℚ) ^ ((if f.exponent = 0 then I.format.emin else
    (f.exponent.toNat : ℤ) - I.bias) - I.format.fractionBits)
  have hvalue : f.rationalValue = (if f.negative then -1 else 1) * a * b := rfl
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have ha' : 0 < a := ha.lt_of_ne (fun ha0 => h (by simp [hvalue, ← ha0]))
  cases hs : f.negative
  · simp [valueSign, hvalue, hs, not_lt.mpr (mul_nonneg ha hb.le)]
  · simp [valueSign, hvalue, hs, mul_pos ha' hb]

private theorem valueSign_scale (q : ℚ) (s : Bool) (n : ℤ) :
    valueSign (q * (2 : ℚ)^n) s = valueSign q s := by
  have hp : (0 : ℚ) < 2^n := by positivity
  simp [valueSign, hp.ne', mul_neg_iff, not_lt.mpr hp.le, hp]

private theorem fields_value_of_toRat {I : Interchange} (d : Datum I) (q : ℚ)
    (h : d.toRat? = some q) : d.fields.rationalValue = q := by
  unfold Datum.toRat? at h
  split at h <;> simp_all

theorem roundWithMode_large (I : Interchange) [I.Valid] (mode : RoundingMode)
    (x : ℚ) (s : Bool) (hx : (2 : ℚ)^(I.format.emax + 1) ≤ |x|) :
    roundWithMode I mode x s = overflowResult I mode (valueSign x s) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact (not_le.mpr (by positivity : 0 < (2 : ℚ)^(I.format.emax + 1))) (by simpa using hx)
  have hxR : (2 : ℝ)^(I.format.emax + 1) ≤ |(x : ℝ)| := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hx
  have hl := (Int.zpow_le_iff_le_log (by norm_num) (abs_pos.mpr (by exact_mod_cast hx0))).mp hxR
  have ho : overflowWithMode I.format mode x = true := by
    apply (overflowWithMode_spec _ _ _).mpr
    unfold Spec.OverflowWithMode
    exact (Spec.maxFinite_lt_next _).trans_le
      ((zpow_le_zpow_right₀ (by norm_num) hl).trans
        (Spec.precisionRound_abs_lower _ _ _ (by exact_mod_cast hx0)))
  unfold roundWithMode
  simp only [ho, dite_true]
  congr 1
  funext e
  cases e <;> simp [roundingFlags, ho]

private theorem roundInt_small (mode : RoundingMode) (x : ℚ)
    (hx : |x| < 1/2) (hx0 : x ≠ 0) :
    roundInt mode x =
      (if x < 0 then -1 else 1) * (tinyCoefficient mode (decide (x < 0)) : ℤ) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hx
  by_cases hn : x < 0
  · have hf : ⌊x⌋ = -1 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
    have hc : ⌈x⌉ = 0 := Int.ceil_eq_iff.mpr (by norm_num; constructor <;> linarith)
    have hm : (2 : ℚ)⁻¹ < x + 1 := by linarith [show (2 : ℚ)⁻¹ = 1/2 by norm_num]
    cases mode <;> simp [roundInt, tinyCoefficient, hf, hc, hn, hm, hm.not_gt]
  · have hh : 0 < x := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hx0)
    have hf : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
    have hc : ⌈x⌉ = 1 := Int.ceil_eq_iff.mpr (by norm_num; constructor <;> linarith)
    have hhalf : x < (2 : ℚ)⁻¹ := by simpa using hu
    cases mode <;> simp [roundInt, tinyCoefficient, hf, hc, hn, hhalf]

theorem roundWithMode_small (I : Interchange) [I.Valid] (mode : RoundingMode)
    (x : ℚ) (s : Bool) (hx0 : x ≠ 0)
    (hx : |x| < (2 : ℚ)^(I.format.emin - I.format.fractionBits - 1)) :
    roundWithMode I mode x s = deepUnderflowResult I mode (valueSign x s) := by
  let F := I.format
  let u := (2 : ℚ)^(F.emin - F.fractionBits)
  let t := valueSign x s
  let m := tinyCoefficient mode t
  have hp : 0 < u := by dsimp [u]; positivity
  have hhalf : |x| < u/2 := by
    simpa [u, F, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)] using hx
  have hexp : Int.log 2 |x| < F.emin - F.fractionBits - 1 :=
    (Int.lt_zpow_iff_log_lt (by norm_num) (abs_pos.mpr hx0)).mp hx
  have hquant : quantum F x = u := by
    unfold quantum quantumExponent u
    rw [max_eq_left (by omega)]
  have hscaled : |x/u| < 1/2 := by
    rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    linarith
  have hsign : valueSign x s = decide (x/u < 0) := by
    simp [valueSign, hx0, div_neg_iff, not_lt.mpr hp.le, hp]
  have hv : scaledRound F mode x = (if t then -1 else 1) * (m : ℚ) * u := by
    unfold scaledRound
    rw [hquant, roundInt_small mode _ hscaled (div_ne_zero hx0 hp.ne')]
    simp [m, t, hsign, apply_ite (Int.cast : ℤ → ℚ)]
  have hm : ∀ mode t, tinyCoefficient mode t ≤ 1 := by
    intro mode t
    cases mode <;> cases t <;> decide +kernel
  have hm := hm mode t
  have hne : scaledRound F mode x ≠ x := by
    rw [hv]
    rcases (show m = 0 ∨ m = 1 by omega) with h | h
    · simpa [h] using hx0.symm
    · intro he
      have habs : |x| = u := by rw [← he, h]; cases t <;> simp [abs_of_pos hp]
      linarith
  have htiny : tinyWithMode F mode x = true := by
    apply (tinyWithMode_spec _ _ _).mpr
    have hh : Int.log 2 |(x : ℝ)| + 1 < F.emin := by rw [log_abs_cast]; omega
    unfold Spec.TinyWithMode Format.minNormal
    exact ⟨lt_of_lt_of_le (by positivity)
        (Spec.precisionRound_abs_lower _ _ _ (by exact_mod_cast hx0)),
      (Spec.precisionRoundWithMode_abs_upper _ _ _).trans_lt
        (zpow_lt_zpow_right₀ (by norm_num) hh)⟩
  have hno : overflowWithMode F mode x = false := by
    apply noOverflow_of_abs_le_max
    have hu : u ≤ (2 : ℚ)^F.emax :=
      zpow_le_zpow_right₀ (by norm_num) (by have := F.exponent_order; omega)
    exact (show |x| ≤ u by linarith).trans (hu.trans (pow_emax_le_maxFinite _))
  have hno' : overflowWithMode I.format mode x ≠ true := by simp [← show F = I.format from rfl, hno]
  have henc := encodeFinite_spec I (scaledRound F mode x) t
    (scaledRound_representable F mode x hno)
  have hms : m < 2^F.precision :=
    hm.trans_lt (one_lt_pow₀ (by norm_num) (by simp [Format.precision]))
  let fields := coefficientFields I t m 0
  have hmSmall : m < 2^I.format.fractionBits :=
    hm.trans_lt (one_lt_pow₀ (by norm_num) (Valid.fraction_pos (I := I)).ne')
  have hfieldsEq : fields = ⟨t, 0, BitVec.ofNat I.format.fractionBits m⟩ := by
    simp [fields, coefficientFields, hmSmall, Nat.mod_eq_of_lt hmSmall]
  obtain ⟨hf, hfields⟩ := coefficientFields_spec I t m 0 hms
    (Nat.zero_le _) (Or.inr rfl) (exponent_space I)
  have hfieldVal : fields.rationalValue = scaledRound F mode x := by
    rw [hv]
    simpa [fields, u, F] using hfields
  have hfieldDec : I.decode? fields.pack = some (scaledRound F mode x : ℝ) := by
    rw [I.decode?_eq fields.pack hf, ← Fields.rationalValue_cast, hfieldVal]
  have hvsign : valueSign (scaledRound F mode x) t = t := by
    rw [hv]
    rcases (show m = 0 ∨ m = 1 by omega) with h | h
    · simp [h, valueSign]
    · cases t <;> simp [h, valueSign, hp.ne', hp.le, hp, neg_ne_zero.mpr hp.ne']
  unfold roundWithMode deepUnderflowResult
  simp only [dif_neg hno']
  congr 1
  · change _ = (⟨t, 0, BitVec.ofNat I.format.fractionBits m⟩ : Fields I).pack
    rw [← hfieldsEq]
    apply finite_word henc.1 hfieldDec
    rw [henc.2, hvsign, Fields.negative_pack]
    rfl
  · funext e
    change roundingFlags F mode x e = _
    cases e <;> simp [roundingFlags, hno, hne, htiny, Flags.union, Flags.singleton]

/-- All five modes give the same default overflow delivery as the unbounded
scale at and above the positive shortcut threshold. -/
theorem scaleB_large_positive (I : Interchange) [I.Valid] (mode : RoundingMode)
    (a : I.Word) (q : ℚ) (n : ℤ) (ha : (Datum.decode I a).toRat? = some q)
    (hq : q ≠ 0) (hn : scaleLimit I.format ≤ n) :
    scaleB I mode a n = overflowResult I mode (Datum.decode I a).fields.negative := by
  let d := Datum.decode I a
  have hv := fields_value_of_toRat d q ha
  have hs : valueSign (q * (2 : ℚ)^n) d.fields.negative = d.fields.negative := by
    rw [valueSign_scale, ← hv, valueSign_fields]
  obtain ⟨hl, _⟩ := finite_abs_bounds I a q ha hq
  have hb : (2 : ℚ)^(I.format.emax + 1) ≤ |q * (2 : ℚ)^n| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2^n)]
    calc
      _ ≤ (2 : ℚ)^((I.format.emin - I.format.fractionBits) + n) :=
        zpow_le_zpow_right₀ (by norm_num) (by unfold scaleLimit at hn; omega)
      _ = _ * (2 : ℚ)^n := zpow_add₀ (by norm_num) _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)
  rw [scaleB, mixedScaleB_finite I I mode a q n ha, roundWithMode_large I mode _ _ hb, hs]

/-- All five modes give the same signed zero or least subnormal and local
flags as the unbounded scale at and below the negative shortcut threshold. -/
theorem scaleB_large_negative (I : Interchange) [I.Valid] (mode : RoundingMode)
    (a : I.Word) (q : ℚ) (n : ℤ) (ha : (Datum.decode I a).toRat? = some q)
    (hq : q ≠ 0) (hn : n ≤ -scaleLimit I.format) :
    scaleB I mode a n = deepUnderflowResult I mode (Datum.decode I a).fields.negative := by
  let d := Datum.decode I a
  have hv := fields_value_of_toRat d q ha
  have hs : valueSign (q * (2 : ℚ)^n) d.fields.negative = d.fields.negative := by
    rw [valueSign_scale, ← hv, valueSign_fields]
  obtain ⟨_, hu⟩ := finite_abs_bounds I a q ha hq
  have hb : |q * (2 : ℚ)^n| < (2 : ℚ)^(I.format.emin - I.format.fractionBits - 1) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2^n)]
    calc
      _ < (2 : ℚ)^(I.format.emax + 1) * (2 : ℚ)^n := mul_lt_mul_of_pos_right hu (by positivity)
      _ = (2 : ℚ)^(I.format.emax + 1 + n) := (zpow_add₀ (by norm_num) _ _).symm
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by unfold scaleLimit at hn; omega)
  rw [scaleB, mixedScaleB_finite I I mode a q n ha,
    roundWithMode_small I mode _ _ (mul_ne_zero hq (by positivity)) hb, hs]

/-- Bounded integer-factor scaling. Only inputs strictly between the two
cutoffs can reach the exact rational exponentiation with the original factor. -/
def scaleBBounded (I : Interchange) [I.Valid] (mode : RoundingMode) (a : I.Word)
    (n : ℤ) : Result I.Word :=
  let d := Datum.decode I a
  match d.toRat? with
  | none => scaleB I mode a 0
  | some q =>
    if q = 0 then scaleB I mode a 0
    else if scaleLimit I.format ≤ n then overflowResult I mode d.fields.negative
    else if n ≤ -scaleLimit I.format then deepUnderflowResult I mode d.fields.negative
    else scaleB I mode a n

/-- The shortcut agrees on the stored word and every flag for every integer factor. -/
theorem scaleBBounded_eq_scaleB (I : Interchange) [I.Valid] (mode : RoundingMode)
    (a : I.Word) (n : ℤ) : scaleBBounded I mode a n = scaleB I mode a n := by
  unfold scaleBBounded
  dsimp only
  cases ha : (Datum.decode I a).toRat? with
  | none =>
    unfold scaleB mixedScaleB
    generalize Datum.decode I a = d at ha ⊢
    cases d <;> simp_all [Datum.toRat?, Datum.isFinite, Datum.isNaN, Datum.isInfinite]
  | some q =>
    dsimp only
    split_ifs with hq hh hl
    · subst q
      simp [scaleB, mixedScaleB_finite I I mode a 0 _ ha]
    · exact (scaleB_large_positive I mode a q n ha hq hh).symm
    · exact (scaleB_large_negative I mode a q n ha hq hl).symm
    · rfl

/-- The Int32 operand is interpreted as a signed integer before scaling. -/
def scaleBInt32 (I : Interchange) [I.Valid] (mode : RoundingMode) (a : I.Word)
    (n : Int32) : Result I.Word :=
  scaleBBounded I mode a n.toInt

theorem scaleBInt32_eq_scaleB (I : Interchange) [I.Valid] (mode : RoundingMode)
    (a : I.Word) (n : Int32) : scaleBInt32 I mode a n = scaleB I mode a n.toInt :=
  scaleBBounded_eq_scaleB I mode a n.toInt

theorem scaleBInt32_spec (I : Interchange) [I.Valid] (mode : RoundingMode)
    (a : I.Word) (n : Int32) :
    Spec.ScaleB I I mode a n.toInt (scaleBInt32 I mode a n) := by
  rw [scaleBInt32_eq_scaleB]
  exact mixedScaleB_spec I I mode a n.toInt

/-- Both extreme Int32 factors select the corresponding range shortcut for
every nonzero finite binary32 or binary64 input and every mode. -/
theorem scaleBInt32_extremes (I : Interchange) [I.Valid] (hI : I = fp32 ∨ I = fp64)
    (mode : RoundingMode) (a : I.Word) (q : ℚ) (ha : (Datum.decode I a).toRat? = some q)
    (hq : q ≠ 0) :
    scaleBInt32 I mode a Int32.minValue =
      deepUnderflowResult I mode (Datum.decode I a).fields.negative ∧
    scaleBInt32 I mode a Int32.maxValue =
      overflowResult I mode (Datum.decode I a).fields.negative := by
  rw [scaleBInt32_eq_scaleB, scaleBInt32_eq_scaleB]
  exact ⟨scaleB_large_negative I mode a q _ ha hq (by rcases hI with rfl | rfl <;> decide +kernel),
    scaleB_large_positive I mode a q _ ha hq (by rcases hI with rfl | rfl <;> decide +kernel)⟩

/-- A zero factor preserves the original finite word, including the zero sign,
and does not raise any exception. -/
theorem scaleBInt32_zero_factor_finite (I : Interchange) [I.Valid] (mode : RoundingMode)
    (a : I.Word) (q : ℚ) (ha : (Datum.decode I a).toRat? = some q) :
    scaleBInt32 I mode a 0 = Result.pure a := by
  let d := Datum.decode I a
  change d.toRat? = some q at ha
  have hv := fields_value_of_toRat d q ha
  have hd : d.fields.negative = I.negative a := by
    simpa [Datum.encode] using congrArg I.negative (Datum.encode_decode I a)
  have hq := rat_representable_of_decode I a q ha
  have hb : |q| ≤ maxFinite I.format := by
    have hh := representable_le_max I.format _ hq
    rw [← maxFinite_cast] at hh
    exact_mod_cast hh
  have ho := noOverflow_of_abs_le_max I.format mode q hb
  have hs := scaledRound_exact I.format mode q hq
  rw [scaleBInt32_eq_scaleB]
  change mixedScaleB I I mode a 0 = Result.pure a
  rw [mixedScaleB_finite I I mode a q 0 ha, zpow_zero, mul_one]
  have hx := roundWithMode_exact I mode q d.fields.negative hq
  have hval : I.decode? a = some (q : ℝ) := by
    rw [← Datum.toRat?_decode]
    change d.toRat?.map _ = _
    rw [ha]
    rfl
  have hsign : I.negative (roundWithMode I mode q d.fields.negative).value = I.negative a := by
    have henc := encodeFinite_spec I (scaledRound I.format mode q) (valueSign q d.fields.negative)
      (scaledRound_representable I.format mode q ho)
    have hsignQ : valueSign q d.fields.negative = d.fields.negative := hv ▸ valueSign_fields d.fields
    have hsg : valueSign (scaledRound I.format mode q) (valueSign q d.fields.negative) =
        I.negative a := by rw [hs, hsignQ, hsignQ, hd]
    simpa [roundWithMode, ho] using henc.2.trans hsg
  exact congrArg₂ Result.mk (finite_word hx.1 hval hsign) hx.2

/-- Both zero encodings pass through exactly at every Int32 scale factor. -/
theorem scaleBInt32_zero_input (I : Interchange) [I.Valid] (mode : RoundingMode) (s : Bool)
    (n : Int32) : scaleBInt32 I mode (Datum.zero s).encode n = Result.pure (Datum.zero s).encode := by
  rw [← scaleBInt32_zero_factor_finite I mode _ 0 (by simp), scaleBInt32_eq_scaleB,
    scaleBInt32_eq_scaleB]
  simp [scaleB, mixedScaleB_finite I I mode _ 0 _ (by simp : (Datum.decode I
    (Datum.zero s).encode).toRat? = some 0)]

/-- Both infinity encodings pass through exactly at every Int32 scale factor. -/
theorem scaleBInt32_infinity (I : Interchange) [I.Valid] (mode : RoundingMode) (s : Bool)
    (n : Int32) : scaleBInt32 I mode (Datum.infinity s).encode n = Result.pure (Datum.infinity s).encode := by
  simp [scaleBInt32_eq_scaleB, scaleB, mixedScaleB, Datum.isNaN, Datum.isInfinite, Datum.fields]

/-- A NaN operand follows the homogeneous quieting and payload rule at every
scale factor, including zero. Only a signaling operand raises invalid. -/
theorem scaleBInt32_nan (I : Interchange) [I.Valid] (mode : RoundingMode) (a : I.Word)
    (n : Int32) (ha : (Datum.decode I a).isNaN = true) :
    Spec.ConvertedNaN I I (Datum.decode I a) (scaleBInt32 I mode a n).value ∧
      (scaleBInt32 I mode a n).flags .invalid = (Datum.decode I a).isSignaling ∧
      ∀ e, e ≠ .invalid → (scaleBInt32 I mode a n).flags e = false := by
  simpa [Spec.ScaleB, ha] using scaleBInt32_spec I mode a n

/-- A quiet NaN preserves its full word and raises no flags. This also covers
the zero-factor case of the homogeneous operation. -/
theorem scaleBInt32_quietNaN (I : Interchange) [I.Valid] (mode : RoundingMode)
    (a : I.Word) (n : Int32) (ha : (Datum.decode I a).classify = .quietNaN) :
    scaleBInt32 I mode a n = Result.pure a := by
  have quiet : ∀ d : Datum I, d.classify = .quietNaN →
      d.isNaN = true ∧ d.isSignaling = false := by
    intro d hd
    cases d <;> simp [Datum.classify, Datum.isNaN, Datum.isSignaling] at hd ⊢
    all_goals split at hd <;> contradiction
  let b := (scaleBInt32 I mode a n).value
  let da := Datum.decode I a
  let db := Datum.decode I b
  obtain ⟨hword, hi, hflags⟩ := scaleBInt32_nan I mode a n (quiet da ha).1
  obtain ⟨hb, hsign, hp⟩ := hword
  have hpay : (I.payload db.fields.fraction).toNat = (I.payload da.fields.fraction).toNat := by
    simpa [da, db, b, Nat.mul_div_cancel _ (by positivity : 0 < 2^(I.format.fractionBits - 1))]
      using hp
  have hb' := quiet db hb
  have ha' := quiet da ha
  have hba : totalOrder I db.encode da.encode = true := by
    apply (totalOrder_nan db da hb'.1 ha'.1 hsign).mpr
    cases db.fields.negative <;> simp [hb'.2, ha'.2, hpay]
  have hab : totalOrder I da.encode db.encode = true := by
    apply (totalOrder_nan da db ha'.1 hb'.1 hsign.symm).mpr
    cases da.fields.negative <;> simp [hb'.2, ha'.2, hpay]
  have hw : b = a := by
    simpa [da, db] using totalOrder_antisymm I db.encode da.encode hba hab
  refine congrArg₂ Result.mk hw ?_
  funext e
  by_cases he : e = .invalid
  · subst e
    exact hi.trans ha'.2
  · exact hflags e he

end FP.IEEE.Software
