import FP.IEEE.Text.Special
import FP.IEEE.Software.BoundedScaling

/-! Hex character conversion for interchange formats. Finite tokens denote
exact rationals. The conversion rounds once in the selected mode and reports
the same local flags as exact rational rounding. -/
namespace FP.IEEE.Software
open Interchange Text

/-- The exact value of a hexadecimal coefficient and its effective scale. The sign
of a written zero is carried separately. -/
def hexRational (negative : Bool) (coefficient : Nat) (scale : Int) : ℚ :=
  let magnitude := (coefficient : ℚ) * (2 : ℚ) ^ scale
  if negative then -magnitude else magnitude

@[simp] theorem hexRational_zero (s : Bool) (e : Int) :
    hexRational s 0 e = 0 := by cases s <;> simp [hexRational]

private theorem hexRational_abs (s : Bool) (m : Nat) (e : Int) :
    |hexRational s m e| = (m : ℚ) * (2 : ℚ) ^ e := by
  cases s <;> simp [hexRational, abs_of_nonneg (by positivity : 0 ≤ (m : ℚ) * 2 ^ e)]

private theorem hexRational_ne_zero (s : Bool) {m : Nat} (e : Int) (hm : m ≠ 0) :
    hexRational s m e ≠ 0 := by
  have h : 0 < (m : ℚ) * (2 : ℚ) ^ e := by positivity
  cases s <;> simp [hexRational, h.ne']

private theorem hexRational_sign (s : Bool) (m : Nat) (e : Int) :
    valueSign (hexRational s m e) s = s := by
  by_cases hm : m = 0
  · subst m
    simp [valueSign]
  · have h : 0 < (m : ℚ) * (2 : ℚ) ^ e := by positivity
    cases s <;> simp [valueSign, hexRational, h.ne', h, h.not_gt]

/-- For a nonzero coefficient, the base-two order of magnitude of the value.
Leading zeros have no effect. -/
def hexOrder (m : Nat) (e : Int) : Int := (Nat.log 2 m : Int) + e

theorem hexOrder_bounds (s : Bool) {m : Nat} (e : Int) (hm : m ≠ 0) :
    (2 : ℚ) ^ hexOrder m e ≤ |hexRational s m e| ∧
    |hexRational s m e| < (2 : ℚ) ^ (hexOrder m e + 1) := by
  have hl : (2 : ℚ) ^ Nat.log 2 m ≤ (m : ℚ) := by exact_mod_cast Nat.pow_log_le_self 2 hm
  have hu : (m : ℚ) < (2 : ℚ) ^ (Nat.log 2 m + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have he : hexOrder m e + 1 = ((Nat.log 2 m + 1 : Nat) : Int) + e := by
    simp [hexOrder, add_right_comm]
  rw [hexRational_abs, he, hexOrder, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
    zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
  exact ⟨mul_le_mul_of_nonneg_right hl (by positivity), mul_lt_mul_of_pos_right hu (by positivity)⟩

/-- A conservative large-magnitude cutoff in binary orders. -/
def hexLargeCutoff (I : Interchange) : Int := max 0 (I.format.emax + 1)

/-- A conservative small-magnitude cutoff in binary orders. Its use in the
shortcut compares against the *upper* power of a nonzero magnitude. -/
def hexSmallCutoff (I : Interchange) : Int := min 0 (I.format.emin - I.format.fractionBits - 1)

/-- In the ordinary rounding branch, the power of two is bounded by the
coefficient's binary order and format-dependent constants. -/
theorem hexScale_fallback_bounds (I : Interchange) (m : Nat) (e : Int)
    (hsmall : hexSmallCutoff I < hexOrder m e + 1)
    (hlarge : hexOrder m e < hexLargeCutoff I) :
    hexSmallCutoff I - (Nat.log 2 m : Int) ≤ e ∧
      e < hexLargeCutoff I - (Nat.log 2 m : Int) := by
  unfold hexOrder at hsmall hlarge
  omega

/-- Separate exact signed zeros and extreme magnitudes before building a
possibly huge power of two. The order includes the full coefficient size. -/
def roundHex (I : Interchange) (mode : RoundingMode) (negative : Bool)
    (coefficient : Nat) (scale : Int) : Result I.Word :=
  if coefficient = 0 then Result.pure (Datum.zero negative).encode
  else
    let order := hexOrder coefficient scale
    if hexLargeCutoff I ≤ order then overflowResult I mode negative
    else if order + 1 ≤ hexSmallCutoff I then deepUnderflowResult I mode negative
    else roundWithMode I mode (hexRational negative coefficient scale) negative

private theorem hex_large_bound (I : Interchange) (s : Bool) {m : Nat} {e : Int}
    (hm : m ≠ 0) (h : hexLargeCutoff I ≤ hexOrder m e) :
    (2 : ℚ) ^ (I.format.emax + 1) ≤ |hexRational s m e| :=
  (zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ((le_max_right _ _).trans h)).trans
    (hexOrder_bounds s e hm).1

private theorem hex_small_bound (I : Interchange) (s : Bool) {m : Nat} {e : Int}
    (hm : m ≠ 0) (h : hexOrder m e + 1 ≤ hexSmallCutoff I) :
    |hexRational s m e| < (2 : ℚ) ^ (I.format.emin - I.format.fractionBits - 1) :=
  (hexOrder_bounds s e hm).2.trans_le
    (zpow_le_zpow_right₀ (by norm_num) (h.trans (min_le_right _ _)))

/-- Every branch implements exactly one rounding of the same rational, including
the complete result word and all flags, for unbounded coefficients and scales. -/
theorem roundHex_eq (I : Interchange) [I.Valid] (mode : RoundingMode)
    (s : Bool) (m : Nat) (e : Int) :
    roundHex I mode s m e = roundWithMode I mode (hexRational s m e) s := by
  by_cases hm : m = 0
  · subst m
    simpa [roundHex] using (exact_zero (I := I) (m := mode) s).symm
  by_cases hl : hexLargeCutoff I ≤ hexOrder m e
  · rw [roundWithMode_large I mode _ _ (hex_large_bound I s hm hl), hexRational_sign]
    simp [roundHex, hm, hl]
  by_cases hs : hexOrder m e + 1 ≤ hexSmallCutoff I
  · rw [roundWithMode_small I mode _ _ (hexRational_ne_zero s e hm)
      (hex_small_bound I s hm hs), hexRational_sign]
    simp [roundHex, hm, hl, hs]
  · simp [roundHex, hm, hl, hs]

/-- Both indicators are mandatory. The exponent is written in base ten.
Each fractional digit shifts the effective binary scale by four. -/
inductive FiniteHex : List Char → Nat → Int → Prop where
  | prefixed (c cs k suffix written) : c = 'x' ∨ c = 'X' →
      Significand .hexadecimal cs k suffix → Exponent 'p' suffix written →
      FiniteHex ('0' :: c :: cs) k.magnitude (written - 4 * (k.fractionalDigits : Int))

private def parseFiniteHex : List Char → Option (Nat × Int)
  | '0' :: c :: cs =>
    if c = 'x' ∨ c = 'X' then
      (scanSignificand .hexadecimal cs).bind fun (k, suffix) =>
        (parseExponent 'p' suffix).map fun written =>
          (k.magnitude, written - 4 * (k.fractionalDigits : Int))
    else none
  | _ => none

private theorem parseFiniteHex_iff {cs : List Char} {m : Nat} {e : Int} :
    parseFiniteHex cs = some (m, e) ↔ FiniteHex cs m e := by
  constructor
  · unfold parseFiniteHex
    split
    · split
      · simp only [Option.bind_eq_some_iff, Prod.exists, scanSignificand_iff,
          Option.map_eq_some_iff, parseExponent_iff, Prod.mk.injEq]
        rintro ⟨k, suffix, h, written, he, rfl, rfl⟩
        exact .prefixed _ _ _ _ _ (by assumption) h he
      · simp
    · simp
  · rintro ⟨c, cs, k, suffix, written, hc, h, he⟩
    simp [parseFiniteHex, hc, scanSignificand_iff.mpr h, parseExponent_iff.mpr he]

inductive HexToken where
  | finite (coefficient : Nat) (scale : Int)
  | special (value : Special)
  deriving DecidableEq, Repr

inductive HexBody : List Char → HexToken → Prop where
  | finite (cs m e) : FiniteHex cs m e → HexBody cs (.finite m e)
  | special (cs v) : SpecialBody cs v → HexBody cs (.special v)

/-- Independent grammar on a whole input string. All characters belong to
the optional sign and a single finite or special body. -/
def HexGrammar (s : String) (negative : Bool) (token : HexToken) : Prop :=
  ∃ cs, Sign s.toList negative cs ∧ HexBody cs token

private theorem finiteHex_not_special {cs : List Char} {m : Nat} {e : Int} {v : Special}
    (hf : FiniteHex cs m e) (hs : SpecialBody cs v) : False := by
  cases hf
  have hl := LowerSpecial.leading hs
  change some '0' = some 'i' ∨ some '0' = some 'n' ∨ some '0' = some 's' at hl
  exact (by decide : ¬ (some '0' = some 'i' ∨ some '0' = some 'n' ∨ some '0' = some 's')) hl

private def parseHexBody (cs : List Char) : Option HexToken :=
  match parseSpecial cs with
  | some v => some (.special v)
  | none => (parseFiniteHex cs).map fun (m, e) => .finite m e

private theorem parseHexBody_iff {cs : List Char} {t : HexToken} :
    parseHexBody cs = some t ↔ HexBody cs t := by
  constructor
  · cases h : parseSpecial cs with
    | none =>
      simp only [parseHexBody, h, Option.map_eq_some_iff, Prod.exists, parseFiniteHex_iff]
      rintro ⟨m, e, hf, rfl⟩
      exact .finite cs m e hf
    | some v =>
      simp only [parseHexBody, h, Option.some.injEq]
      rintro rfl
      exact .special _ _ (parseSpecial_iff.mp h)
  · intro h
    cases h with
    | special v hs => simp [parseHexBody, parseSpecial_iff.mpr hs]
    | finite m e hf =>
      have hn : parseSpecial cs = none := Option.eq_none_iff_forall_ne_some.mpr
        (fun _ h => finiteHex_not_special hf (parseSpecial_iff.mp h))
      simp [parseHexBody, hn, parseFiniteHex_iff.mpr hf]

/-- Lexical parsing independent of the target format and rounding mode. -/
def parseHexToken (s : String) : Option (Bool × HexToken) :=
  let (neg, cs) := scanSign s.toList
  (parseHexBody cs).map fun t => (neg, t)

theorem parseHexToken_iff {s : String} {negative : Bool} {t : HexToken} :
    parseHexToken s = some (negative, t) ↔ HexGrammar s negative t := by
  obtain ⟨neg, cs, h⟩ : ∃ neg cs, scanSign s.toList = (neg, cs) := ⟨_, _, Prod.eta _ |>.symm⟩
  simp only [parseHexToken, h, Option.map_eq_some_iff, Prod.mk.injEq, parseHexBody_iff,
    HexGrammar, ← scanSign_iff]
  constructor
  · rintro ⟨_, hb, rfl, rfl⟩
    exact ⟨cs, ⟨rfl, rfl⟩, hb⟩
  · rintro ⟨bs, ⟨rfl, rfl⟩, hb⟩
    exact ⟨t, hb, rfl, rfl⟩

def HexToken.Fits (I : Interchange) : HexToken → Prop
  | .finite .. => True
  | .special v => v.Fits I

/-- Result semantics after lexing. The finite clause is the exact-real
rounding contract, which specifies the sign and each local exception. -/
def HexToken.Delivers (I : Interchange) [I.Valid] (mode : RoundingMode)
    (negative : Bool) : HexToken → Result I.Word → Prop
  | .finite m e, out => Spec.Rounding I mode (hexRational negative m e : ℝ) negative out
  | .special v, out => v.Fits I ∧ out = specialResult I negative v

private def convertHexToken (I : Interchange) [I.Valid] (mode : RoundingMode)
    (negative : Bool) : HexToken → Option (Result I.Word)
  | .finite m e => some (roundHex I mode negative m e)
  | .special v => deliverSpecial I negative v

private theorem convertHexToken_iff (I : Interchange) [I.Valid] (mode : RoundingMode)
    (negative : Bool) (t : HexToken) (out : Result I.Word) :
    convertHexToken I mode negative t = some out ↔ t.Delivers I mode negative out := by
  cases t with
  | special v => exact deliverSpecial_iff I negative v out
  | finite m e =>
    simp only [convertHexToken, roundHex_eq, Option.some.injEq, HexToken.Delivers]
    have h := roundWithMode_spec I mode (hexRational negative m e) negative
    exact ⟨fun he => he ▸ h, fun ho => rounding_unique h ho⟩

/-- Convert one complete hex token using the selected rounding mode.
Return `none` on malformed input or a NaN payload too wide for the target. -/
def parseHex (I : Interchange) [I.Valid] (mode : RoundingMode) (s : String) :
    Option (Result I.Word) :=
  (parseHexToken s).bind fun (negative, token) => convertHexToken I mode negative token

abbrev parseHex32 := parseHex fp32
abbrev parseHex64 := parseHex fp64

/-- Soundness and completeness of conversion, including the full result semantics. -/
theorem parseHex_iff (I : Interchange) [I.Valid] (mode : RoundingMode) (s : String)
    (out : Result I.Word) :
    parseHex I mode s = some out ↔
      ∃ negative t, HexGrammar s negative t ∧ t.Delivers I mode negative out := by
  simp only [parseHex, Option.bind_eq_some_iff, Prod.exists, parseHexToken_iff,
    convertHexToken_iff]

/-- Exactly malformed strings and out-of-range payloads are rejected. -/
theorem parseHex_none_iff (I : Interchange) [I.Valid] (mode : RoundingMode) (s : String) :
    parseHex I mode s = none ↔ ¬ ∃ negative t, HexGrammar s negative t ∧ t.Fits I := by
  constructor
  · rintro h ⟨negative, t, hg, hf⟩
    have hn := Option.eq_none_iff_forall_ne_some.mp h
    cases t with
    | finite m e =>
      exact hn _ ((parseHex_iff I mode s _).mpr
        ⟨negative, _, hg, roundWithMode_spec I mode (hexRational negative m e) negative⟩)
    | special v =>
      exact hn _ ((parseHex_iff I mode s _).mpr ⟨negative, _, hg, hf, rfl⟩)
  · intro h
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro out hout
    obtain ⟨negative, t, hg, hd⟩ := (parseHex_iff I mode s out).mp hout
    exact h ⟨negative, t, hg, by cases t; exacts [trivial, hd.1]⟩

/-- The full finite outcome phrased as an equation, for use by renderers. -/
theorem parseHex_of_finite (I : Interchange) [I.Valid] (mode : RoundingMode)
    {s : String} {negative : Bool} {m : Nat} {e : Int}
    (h : HexGrammar s negative (.finite m e)) :
    parseHex I mode s = some (roundWithMode I mode (hexRational negative m e) negative) :=
  (parseHex_iff I mode s _).mpr
    ⟨negative, _, h, roundWithMode_spec I mode (hexRational negative m e) negative⟩

/-- Exact signed zero never raises a flag, even for an extreme written exponent. -/
theorem parseHex_of_zero (I : Interchange) [I.Valid] (mode : RoundingMode)
    {s : String} {negative : Bool} {e : Int} (h : HexGrammar s negative (.finite 0 e)) :
    parseHex I mode s = some (Result.pure (Datum.zero negative).encode) := by
  rw [parseHex_of_finite I mode h, hexRational_zero, exact_zero]

/-- A renderable special with fitting payload delivers the prescribed word and flags. -/
theorem parseHex_of_special (I : Interchange) [I.Valid] (mode : RoundingMode)
    {s : String} {negative : Bool} {v : Special} (h : HexGrammar s negative (.special v))
    (hf : v.Fits I) :
    parseHex I mode s = some (specialResult I negative v) :=
  (parseHex_iff I mode s _).mpr ⟨negative, _, h, hf, rfl⟩

end FP.IEEE.Software
