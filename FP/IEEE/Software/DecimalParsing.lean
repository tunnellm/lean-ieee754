import FP.IEEE.Text.Special
import FP.IEEE.Software.BoundedScaling

/-! Decimal character conversion for interchange formats. Finite tokens denote
exact rationals. The conversion rounds once in the selected mode and reports
the same local flags as exact rational rounding. -/
namespace FP.IEEE.Software
open Interchange Text

/-- The exact value of a decimal coefficient and its effective scale. The sign
of a written zero is carried separately. -/
def decimalRational (negative : Bool) (coefficient : Nat) (scale : Int) : ℚ :=
  let magnitude := (coefficient : ℚ) * (10 : ℚ) ^ scale
  if negative then -magnitude else magnitude

@[simp] theorem decimalRational_zero (s : Bool) (e : Int) :
    decimalRational s 0 e = 0 := by cases s <;> simp [decimalRational]

private theorem decimalRational_abs (s : Bool) (m : Nat) (e : Int) :
    |decimalRational s m e| = (m : ℚ) * (10 : ℚ) ^ e := by
  cases s <;> simp [decimalRational, abs_of_nonneg (by positivity : 0 ≤ (m : ℚ) * 10 ^ e)]

private theorem decimalRational_ne_zero (s : Bool) {m : Nat} (e : Int) (hm : m ≠ 0) :
    decimalRational s m e ≠ 0 := by
  have h : 0 < (m : ℚ) * (10 : ℚ) ^ e := by positivity
  cases s <;> simp [decimalRational, h.ne']

private theorem decimalRational_sign (s : Bool) (m : Nat) (e : Int) :
    valueSign (decimalRational s m e) s = s := by
  by_cases hm : m = 0
  · subst m
    simp [valueSign]
  · have h : 0 < (m : ℚ) * (10 : ℚ) ^ e := by positivity
    cases s <;> simp [valueSign, decimalRational, h.ne', h, h.not_gt]

/-- For a nonzero coefficient, the base-ten order of magnitude of the value.
Leading zeros have no effect. -/
def decimalOrder (m : Nat) (e : Int) : Int := (Nat.log 10 m : Int) + e

theorem decimalOrder_bounds (s : Bool) {m : Nat} (e : Int) (hm : m ≠ 0) :
    (10 : ℚ) ^ decimalOrder m e ≤ |decimalRational s m e| ∧
    |decimalRational s m e| < (10 : ℚ) ^ (decimalOrder m e + 1) := by
  have hl : (10 : ℚ) ^ Nat.log 10 m ≤ (m : ℚ) := by exact_mod_cast Nat.pow_log_le_self 10 hm
  have hu : (m : ℚ) < (10 : ℚ) ^ (Nat.log 10 m + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 10) m
  have he : decimalOrder m e + 1 = ((Nat.log 10 m + 1 : Nat) : Int) + e := by
    simp [decimalOrder, add_right_comm]
  rw [decimalRational_abs, he, decimalOrder, zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0),
    zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
  exact ⟨mul_le_mul_of_nonneg_right hl (by positivity), mul_lt_mul_of_pos_right hu (by positivity)⟩

/-- A conservative large-magnitude cutoff in decimal orders. -/
def decimalLargeCutoff (I : Interchange) : Int := max 0 (I.format.emax + 1)

/-- A conservative small-magnitude cutoff in decimal orders. Its use in the
shortcut compares against the *upper* decade of a nonzero magnitude. -/
def decimalSmallCutoff (I : Interchange) : Int := min 0 (I.format.emin - I.format.fractionBits - 1)

/-- In the ordinary rounding branch, the power of ten is bounded by the
coefficient's decimal order and format-dependent constants. -/
theorem decimalScale_fallback_bounds (I : Interchange) (m : Nat) (e : Int)
    (hsmall : decimalSmallCutoff I < decimalOrder m e + 1)
    (hlarge : decimalOrder m e < decimalLargeCutoff I) :
    decimalSmallCutoff I - (Nat.log 10 m : Int) ≤ e ∧
      e < decimalLargeCutoff I - (Nat.log 10 m : Int) := by
  unfold decimalOrder at hsmall hlarge
  omega

/-- Separate exact signed zeros and extreme magnitudes before building a
possibly huge power of ten. The order includes the full coefficient size. -/
def roundDecimal (I : Interchange) (mode : RoundingMode) (negative : Bool)
    (coefficient : Nat) (scale : Int) : Result I.Word :=
  if coefficient = 0 then Result.pure (Datum.zero negative).encode
  else
    let order := decimalOrder coefficient scale
    if decimalLargeCutoff I ≤ order then overflowResult I mode negative
    else if order + 1 ≤ decimalSmallCutoff I then deepUnderflowResult I mode negative
    else roundWithMode I mode (decimalRational negative coefficient scale) negative

private theorem decimal_large_bound (I : Interchange) (s : Bool) {m : Nat} {e : Int}
    (hm : m ≠ 0) (h : decimalLargeCutoff I ≤ decimalOrder m e) :
    (2 : ℚ) ^ (I.format.emax + 1) ≤ |decimalRational s m e| := by
  have h₁ : I.format.emax + 1 ≤ decimalOrder m e := (le_max_right _ _).trans h
  have h₂ : 0 ≤ decimalOrder m e := (le_max_left _ _).trans h
  calc
    (2 : ℚ) ^ (I.format.emax + 1) ≤ (2 : ℚ) ^ decimalOrder m e :=
      zpow_le_zpow_right₀ (by norm_num) h₁
    _ ≤ (10 : ℚ) ^ decimalOrder m e := zpow_le_zpow_left₀ h₂ (by norm_num) (by norm_num)
    _ ≤ |decimalRational s m e| := (decimalOrder_bounds s e hm).1

private theorem decimal_small_bound (I : Interchange) (s : Bool) {m : Nat} {e : Int}
    (hm : m ≠ 0) (h : decimalOrder m e + 1 ≤ decimalSmallCutoff I) :
    |decimalRational s m e| < (2 : ℚ) ^ (I.format.emin - I.format.fractionBits - 1) := by
  let t := decimalOrder m e + 1
  have h₁ : t ≤ I.format.emin - I.format.fractionBits - 1 := h.trans (min_le_right _ _)
  have h₂ : t ≤ 0 := h.trans (min_le_left _ _)
  have hpow : (2 : ℚ) ^ (-t) ≤ (10 : ℚ) ^ (-t) :=
    zpow_le_zpow_left₀ (by omega) (by norm_num) (by norm_num)
  have hpow' : (10 : ℚ) ^ t ≤ (2 : ℚ) ^ t := by
    simpa only [← zpow_neg, neg_neg] using inv_anti₀ (by positivity) hpow
  calc
    |decimalRational s m e| < (10 : ℚ) ^ t := (decimalOrder_bounds s e hm).2
    _ ≤ (2 : ℚ) ^ t := hpow'
    _ ≤ (2 : ℚ) ^ (I.format.emin - I.format.fractionBits - 1) :=
      zpow_le_zpow_right₀ (by norm_num) h₁

/-- Every branch implements exactly one rounding of the same rational, including
the complete result word and all flags, for unbounded coefficients and scales. -/
theorem roundDecimal_eq (I : Interchange) [I.Valid] (mode : RoundingMode)
    (s : Bool) (m : Nat) (e : Int) :
    roundDecimal I mode s m e = roundWithMode I mode (decimalRational s m e) s := by
  by_cases hm : m = 0
  · subst m
    simpa [roundDecimal] using (exact_zero (I := I) (m := mode) s).symm
  by_cases hl : decimalLargeCutoff I ≤ decimalOrder m e
  · rw [roundWithMode_large I mode _ _ (decimal_large_bound I s hm hl), decimalRational_sign]
    simp [roundDecimal, hm, hl]
  by_cases hs : decimalOrder m e + 1 ≤ decimalSmallCutoff I
  · rw [roundWithMode_small I mode _ _ (decimalRational_ne_zero s e hm)
      (decimal_small_bound I s hm hs), decimalRational_sign]
    simp [roundDecimal, hm, hl, hs]
  · simp [roundDecimal, hm, hl, hs]

/-- Decimal exponent suffix, absent with value zero or introduced by `e` or `E`. -/
inductive DecimalExponent : List Char → Int → Prop where
  | absent : DecimalExponent [] 0
  | present (cs e) : Exponent 'e' cs e → DecimalExponent cs e

private def parseDecimalExponent (cs : List Char) : Option Int :=
  if cs = [] then some 0 else parseExponent 'e' cs

private theorem parseDecimalExponent_iff {cs : List Char} {e : Int} :
    parseDecimalExponent cs = some e ↔ DecimalExponent cs e := by
  constructor
  · by_cases h : cs = []
    · subst cs
      simp only [parseDecimalExponent, ↓reduceIte, Option.some.injEq]
      rintro rfl
      exact .absent
    · simp only [parseDecimalExponent, h, ↓reduceIte, parseExponent_iff]
      exact .present _ _
  · intro h
    cases h with
    | absent => rfl
    | present cs e he =>
      cases he with
      | marked c cs e hc hd =>
        simp [parseDecimalExponent, parseExponent, hc, parseSignedDecimal_iff, hd]

/-- Unsigned finite decimal body with its exact coefficient and effective
scale. Every written fractional digit subtracts one from the scale. -/
def FiniteDecimal (cs : List Char) (m : Nat) (e : Int) : Prop :=
  ∃ k suffix written, Significand .decimal cs k suffix ∧ DecimalExponent suffix written ∧
    m = k.magnitude ∧ e = written - (k.fractionalDigits : Int)

private def parseFiniteDecimal (cs : List Char) : Option (Nat × Int) :=
  (scanSignificand .decimal cs).bind fun (k, suffix) =>
    (parseDecimalExponent suffix).map fun written =>
      (k.magnitude, written - (k.fractionalDigits : Int))

private theorem parseFiniteDecimal_iff {cs : List Char} {m : Nat} {e : Int} :
    parseFiniteDecimal cs = some (m, e) ↔ FiniteDecimal cs m e := by
  simp only [parseFiniteDecimal, Option.bind_eq_some_iff, Prod.exists, scanSignificand_iff,
    Option.map_eq_some_iff, parseDecimalExponent_iff, Prod.mk.injEq, FiniteDecimal]
  constructor
  · rintro ⟨k, suffix, h, written, he, rfl, rfl⟩
    exact ⟨k, suffix, written, h, he, rfl, rfl⟩
  · rintro ⟨k, suffix, written, h, he, rfl, rfl⟩
    exact ⟨k, suffix, h, written, he, rfl, rfl⟩

inductive DecimalToken where
  | finite (coefficient : Nat) (scale : Int)
  | special (value : Special)
  deriving DecidableEq, Repr

inductive DecimalBody : List Char → DecimalToken → Prop where
  | finite (cs m e) : FiniteDecimal cs m e → DecimalBody cs (.finite m e)
  | special (cs v) : SpecialBody cs v → DecimalBody cs (.special v)

/-- Independent grammar on a whole input string. All characters belong to
the optional sign and a single finite or special body. -/
def DecimalGrammar (s : String) (negative : Bool) (token : DecimalToken) : Prop :=
  ∃ cs, Sign s.toList negative cs ∧ DecimalBody cs token

private theorem finiteDecimal_not_special {cs : List Char} {m : Nat} {e : Int} {v : Special}
    (hf : FiniteDecimal cs m e) (hs : SpecialBody cs v) : False := by
  obtain ⟨k, suffix, _, hf, _⟩ := hf
  obtain ⟨c, hc, hstart⟩ := hf.leading
  have hrange : c.toNat ≤ 57 := by
    rcases hstart with hd | rfl
    · have : '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat := by simpa [Digit] using hd
      exact this.2
    · decide +kernel
  have hcase : c.toLower = c := by
    have hn : ¬ ('A'.val ≤ c.val ∧ c.val ≤ 'Z'.val) := by
      change ¬ (65 ≤ c.toNat ∧ c.toNat ≤ 90)
      omega
    unfold Char.toLower
    exact dif_neg hn
  have hl := LowerSpecial.leading hs
  rw [List.head?_map, hc, Option.map_some, hcase] at hl
  simp only [Option.some.injEq] at hl
  rcases hl with rfl | rfl | rfl
  · exact (by decide +kernel : ¬ 'i'.toNat ≤ 57) hrange
  · exact (by decide +kernel : ¬ 'n'.toNat ≤ 57) hrange
  · exact (by decide +kernel : ¬ 's'.toNat ≤ 57) hrange

private def parseDecimalBody (cs : List Char) : Option DecimalToken :=
  match parseSpecial cs with
  | some v => some (.special v)
  | none => (parseFiniteDecimal cs).map fun (m, e) => .finite m e

private theorem parseDecimalBody_iff {cs : List Char} {t : DecimalToken} :
    parseDecimalBody cs = some t ↔ DecimalBody cs t := by
  constructor
  · cases h : parseSpecial cs with
    | none =>
      simp only [parseDecimalBody, h, Option.map_eq_some_iff, Prod.exists, parseFiniteDecimal_iff]
      rintro ⟨m, e, hf, rfl⟩
      exact .finite cs m e hf
    | some v =>
      simp only [parseDecimalBody, h, Option.some.injEq]
      rintro rfl
      exact .special _ _ (parseSpecial_iff.mp h)
  · intro h
    cases h with
    | special v hs => simp [parseDecimalBody, parseSpecial_iff.mpr hs]
    | finite m e hf =>
      have hn : parseSpecial cs = none := Option.eq_none_iff_forall_ne_some.mpr
        (fun _ h => finiteDecimal_not_special hf (parseSpecial_iff.mp h))
      simp [parseDecimalBody, hn, parseFiniteDecimal_iff.mpr hf]

/-- Lexical parsing independent of the target format and rounding mode. -/
def parseDecimalToken (s : String) : Option (Bool × DecimalToken) :=
  let (neg, cs) := scanSign s.toList
  (parseDecimalBody cs).map fun t => (neg, t)

theorem parseDecimalToken_iff {s : String} {negative : Bool} {t : DecimalToken} :
    parseDecimalToken s = some (negative, t) ↔ DecimalGrammar s negative t := by
  obtain ⟨neg, cs, h⟩ : ∃ neg cs, scanSign s.toList = (neg, cs) := ⟨_, _, Prod.eta _ |>.symm⟩
  simp only [parseDecimalToken, h, Option.map_eq_some_iff, Prod.mk.injEq, parseDecimalBody_iff,
    DecimalGrammar, ← scanSign_iff]
  constructor
  · rintro ⟨_, hb, rfl, rfl⟩
    exact ⟨cs, ⟨rfl, rfl⟩, hb⟩
  · rintro ⟨bs, ⟨rfl, rfl⟩, hb⟩
    exact ⟨t, hb, rfl, rfl⟩

def DecimalToken.Fits (I : Interchange) : DecimalToken → Prop
  | .finite .. => True
  | .special v => v.Fits I

/-- Result semantics after lexing. The finite clause is the exact-real
rounding contract, which specifies the sign and each local exception. -/
def DecimalToken.Delivers (I : Interchange) [I.Valid] (mode : RoundingMode)
    (negative : Bool) : DecimalToken → Result I.Word → Prop
  | .finite m e, out => Spec.Rounding I mode (decimalRational negative m e : ℝ) negative out
  | .special v, out => v.Fits I ∧ out = specialResult I negative v

private def convertDecimalToken (I : Interchange) [I.Valid] (mode : RoundingMode)
    (negative : Bool) : DecimalToken → Option (Result I.Word)
  | .finite m e => some (roundDecimal I mode negative m e)
  | .special v => deliverSpecial I negative v

private theorem convertDecimalToken_iff (I : Interchange) [I.Valid] (mode : RoundingMode)
    (negative : Bool) (t : DecimalToken) (out : Result I.Word) :
    convertDecimalToken I mode negative t = some out ↔ t.Delivers I mode negative out := by
  cases t with
  | special v => exact deliverSpecial_iff I negative v out
  | finite m e =>
    simp only [convertDecimalToken, roundDecimal_eq, Option.some.injEq, DecimalToken.Delivers]
    have h := roundWithMode_spec I mode (decimalRational negative m e) negative
    exact ⟨fun he => he ▸ h, fun ho => rounding_unique h ho⟩

/-- Convert one complete decimal token using the selected rounding mode.
Return `none` on malformed input or a NaN payload too wide for the target. -/
def parseDecimal (I : Interchange) [I.Valid] (mode : RoundingMode) (s : String) :
    Option (Result I.Word) :=
  (parseDecimalToken s).bind fun (negative, token) => convertDecimalToken I mode negative token

abbrev parseDecimal32 := parseDecimal fp32
abbrev parseDecimal64 := parseDecimal fp64

/-- Soundness and completeness of conversion, including the full result semantics. -/
theorem parseDecimal_iff (I : Interchange) [I.Valid] (mode : RoundingMode) (s : String)
    (out : Result I.Word) :
    parseDecimal I mode s = some out ↔
      ∃ negative t, DecimalGrammar s negative t ∧ t.Delivers I mode negative out := by
  simp only [parseDecimal, Option.bind_eq_some_iff, Prod.exists, parseDecimalToken_iff,
    convertDecimalToken_iff]

/-- Exactly malformed strings and out-of-range payloads are rejected. -/
theorem parseDecimal_none_iff (I : Interchange) [I.Valid] (mode : RoundingMode) (s : String) :
    parseDecimal I mode s = none ↔ ¬ ∃ negative t, DecimalGrammar s negative t ∧ t.Fits I := by
  constructor
  · rintro h ⟨negative, t, hg, hf⟩
    have hn := Option.eq_none_iff_forall_ne_some.mp h
    cases t with
    | finite m e =>
      exact hn _ ((parseDecimal_iff I mode s _).mpr
        ⟨negative, _, hg, roundWithMode_spec I mode (decimalRational negative m e) negative⟩)
    | special v =>
      exact hn _ ((parseDecimal_iff I mode s _).mpr ⟨negative, _, hg, hf, rfl⟩)
  · intro h
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro out hout
    obtain ⟨negative, t, hg, hd⟩ := (parseDecimal_iff I mode s out).mp hout
    exact h ⟨negative, t, hg, by cases t; exacts [trivial, hd.1]⟩

/-- The full finite outcome phrased as an equation, for use by renderers. -/
theorem parseDecimal_of_finite (I : Interchange) [I.Valid] (mode : RoundingMode)
    {s : String} {negative : Bool} {m : Nat} {e : Int}
    (h : DecimalGrammar s negative (.finite m e)) :
    parseDecimal I mode s = some (roundWithMode I mode (decimalRational negative m e) negative) :=
  (parseDecimal_iff I mode s _).mpr
    ⟨negative, _, h, roundWithMode_spec I mode (decimalRational negative m e) negative⟩

/-- Exact signed zero never raises a flag, even for an extreme written exponent. -/
theorem parseDecimal_of_zero (I : Interchange) [I.Valid] (mode : RoundingMode)
    {s : String} {negative : Bool} {e : Int} (h : DecimalGrammar s negative (.finite 0 e)) :
    parseDecimal I mode s = some (Result.pure (Datum.zero negative).encode) := by
  rw [parseDecimal_of_finite I mode h, decimalRational_zero, exact_zero]

/-- A renderable special with fitting payload delivers the prescribed word and flags. -/
theorem parseDecimal_of_special (I : Interchange) [I.Valid] (mode : RoundingMode)
    {s : String} {negative : Bool} {v : Special} (h : DecimalGrammar s negative (.special v))
    (hf : v.Fits I) :
    parseDecimal I mode s = some (specialResult I negative v) :=
  (parseDecimal_iff I mode s _).mpr ⟨negative, _, h, hf, rfl⟩

end FP.IEEE.Software
