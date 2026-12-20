import FP.IEEE.Software.HexPrecision
import FP.IEEE.Software.Conversion
import FP.IEEE.Text.Rendering
import FP.IEEE.Text.HexDigits

namespace FP.IEEE.Software
open Interchange Text
namespace Hex

/-- Emit one digit before the point and exactly n digits after it. -/
def render (s : Bool) (n k : ℕ) (e : ℤ) : String :=
  let body := '0' :: 'x' :: hexChar ⟨k / 16 ^ n % 16, Nat.mod_lt _ (by decide)⟩ ::
    '.' :: (hexDigits n (k % 16 ^ n) ++ renderExponent 'p' e)
  String.ofList (renderSign s body)

theorem render_grammar (s : Bool) (n k : ℕ) (e : ℤ) (hk : k < 16 ^ (n+1)) :
    HexGrammar (render s n k e) s (.finite k (e - 4 * n)) := by
  let c := hexChar ⟨k / 16 ^ n % 16, Nat.mod_lt _ (by decide)⟩
  have hvalue : digitsValue .hexadecimal ([c] ++ hexDigits n (k % 16 ^ n)) = k := by
    have hd : k / 16 ^ n < 16 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rwa [mul_comm, ← pow_succ])
    rw [digitsValue_append, hexDigits_length,
      hexDigits_value _ _ (Nat.mod_lt _ (by positivity))]
    simp only [c, digitsValue, List.foldl_cons, List.foldl_nil, zero_mul, zero_add,
      (hexChar_spec _).2, Nat.mod_eq_of_lt hd, Radix.base]
    rw [mul_comm, Nat.div_add_mod]
  have hf := Significand.point (r := .hexadecimal) [c] (hexDigits n (k % 16 ^ n))
    (renderExponent 'p' e) (by simpa [Digits] using (hexChar_spec
      ⟨k / 16 ^ n % 16, Nat.mod_lt _ (by decide)⟩).1) (hexDigits_digits n (k % 16 ^ n))
      (Or.inl (by simp)) (by change ¬Digit .hexadecimal 'p'; decide)
  rw [hvalue, hexDigits_length] at hf
  simp only [HexGrammar, render, String.toList_ofList]
  refine ⟨_, renderSign_sign _ _ (by simp) (by simp), .finite _ _ _ ?_⟩
  exact .prefixed _ _ _ _ _ (Or.inl rfl) hf (renderExponent_exponent 'p' e rfl)

def special (I : Interchange) (w : I.Word) : Special :=
  let d := Datum.decode I w
  if d.isNaN then .nan d.isSignaling (I.payload d.fields.fraction).toNat else .infinity

theorem special_fits (I : Interchange) (w : I.Word) : (special I w).Fits I := by
  unfold special
  dsimp only
  split
  · exact BitVec.isLt _
  · trivial

end Hex

/-- Omit precision for exact output. Explicit precision counts fractional hex
digits. A signaling NaN is written as snan(payload) without raising invalid. -/
def formatHex (I : Interchange) (mode : RoundingMode) (precision : Option ℕ) (w : I.Word) :
    Result String :=
  if I.IsFinite w then
    let n := Hex.places I precision
    let a := Hex.select I w n mode
    ⟨Hex.render (I.negative w) n a.1.natAbs (Hex.leading I w),
      fun e => (e == .inexact) && a.2⟩
  else Result.pure (renderSpecialString (I.negative w) (Hex.special I w))

abbrev formatHex32 := formatHex fp32
abbrev formatHex64 := formatHex fp64

open Hex
variable (I : Interchange) [I.Valid] (mode : RoundingMode) (p : Option ℕ) (w : I.Word)

omit [I.Valid] in
theorem formatHex_finite (hf : I.IsFinite w) :
    let n := places I p
    let out := formatHex I mode p w
    let k := (Hex.select I w n mode).1
    let e := leading I w - 4 * n
    HexGrammar out.value (I.negative w) (.finite k.natAbs e) ∧
    k = Spec.roundInteger mode (I.value w / (2 : ℝ) ^ e) ∧
    (hexRational (I.negative w) k.natAbs e : ℝ) = (k : ℝ) * 2 ^ e ∧
    ∀ f, out.flags f = true ↔ f = .inexact ∧ (k : ℝ) * 2 ^ e ≠ I.value w := by
  dsimp only
  rw [formatHex, if_pos hf]
  refine ⟨render_grammar _ _ _ _ (digits_fit I w _ mode), (selection I w _ mode).1, ?_, ?_⟩
  · have h := congrArg (fun z : ℤ => (z : ℝ)) (signed_digits I w (places I p) mode)
    cases hs : I.negative w <;>
      simp only [hs, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast, Int.cast_neg,
        hexRational, Rat.cast_neg, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow,
        Rat.cast_ofNat] at h ⊢ <;> rw [← h]
    ring
  · intro f
    simp [(selection I w (places I p) mode).2]

theorem formatHex_special (readMode : RoundingMode) (hf : ¬ I.IsFinite w) :
    (formatHex I mode p w).flags = Flags.empty ∧
    parseHex I readMode (formatHex I mode p w).value =
      some (specialResult I (I.negative w) (special I w)) := by
  rw [formatHex, if_neg hf]
  obtain ⟨hs,hb⟩ := renderSpecialString_grammar (I.negative w) (special I w)
  exact ⟨rfl, parseHex_of_special I readMode ⟨_,hs,.special _ _ hb⟩ (special_fits I w)⟩

/-- Formatting never signals on a special. Parsing that output has exactly
the word and flags of same-format conversion, including sNaN quieting. -/
theorem formatHex_special_convert (readMode : RoundingMode) (hf : ¬ I.IsFinite w) :
    parseHex I readMode (formatHex I mode p w).value = some (convert I I readMode w) := by
  rw [(formatHex_special I mode p w readMode hf).2]
  have hs : (Datum.decode I w).fields.negative = I.negative w := by
    simpa [Datum.encode] using congrArg I.negative (Datum.encode_decode I w)
  have hn : (Datum.decode I w).isFinite ≠ true := by
    rw [ne_eq, Datum.isFinite_iff, ← Fields.isFinite_pack]
    change ¬ I.IsFinite (Datum.decode I w).encode
    rwa [Datum.encode_decode]
  have ha (a b : ℕ) : alignedPayload a a b = b := Nat.mul_div_cancel _ (by positivity)
  rw [← hs]
  unfold special convert
  revert hn
  cases Datum.decode I w <;> intro hn <;> try exact False.elim (hn rfl)
  all_goals
    simp_all only [Datum.isFinite, Datum.isNaN, Datum.isInfinite, Datum.isSignaling,
      Bool.false_eq_true, ↓reduceIte, specialResult, convertNaN,
      Bool.and_true, Bool.and_false]
  all_goals rfl

/-- An exact output, including a signed zero, reparses to the identical word
with all flags clear, independently of both rounding directions. -/
theorem formatHex_roundtrip (readMode : RoundingMode) (hf : I.IsFinite w)
    (hp : I.format.fractionBits ≤ 4 * places I p) :
    (formatHex I mode p w).flags = Flags.empty ∧
    parseHex I readMode (formatHex I mode p w).value = some (Result.pure w) := by
  obtain ⟨hg,_,hv,he⟩ := formatHex_finite I mode p w hf
  obtain ⟨_,hi⟩ := sufficient I w (places I p) mode hp
  have hu := (selection I w (places I p) mode).2
  rw [hi] at hu
  have hx := not_ne_iff.mp (mt hu.mpr (by decide))
  rw [hx] at hv
  refine ⟨?_, ?_⟩
  · funext f
    apply Bool.eq_false_iff.mpr
    rw [ne_eq, he, hx]
    simp
  rw [parseHex_of_finite I readMode hg]
  obtain ⟨hd,hflags⟩ := roundWithMode_exact I readMode _ (I.negative w)
    (hv.symm ▸ I.value_representable w hf)
  rw [hv] at hd
  have hdw := I.decode?_eq w hf
  apply congrArg some
  refine congrArg₂ Result.mk (finite_word hd (I.decode?_eq w hf) ?_) hflags
  by_cases hz : I.value w = 0
  · rw [hz] at hd hv
    exact (rounded_zero_sign _ _ _ _ hd).trans (by rw [hv]; simp [Spec.realSign])
  have nonzero_sign {a : I.Word} {x : ℝ} (ha : I.decode? a = some x) (hx : x ≠ 0) :
      I.negative a = true ↔ x < 0 := by
    unfold decode? at ha
    split at ha <;> simp only [Option.some.injEq, reduceCtorEq] at ha
    subst x
    have hm : 0 ≤ (I.mantissa a : ℝ) * (2 : ℝ) ^ I.scaleExponent a := by positivity
    unfold Interchange.value at hx ⊢
    cases hs : I.negative a
    · simpa [hs] using hm
    · simp [hs] at hx ⊢
      have := hx.1
      positivity
  exact Bool.eq_iff_iff.mpr ((nonzero_sign hd hz).trans (nonzero_sign hdw hz).symm)

theorem formatHex_exact (readMode : RoundingMode) (hf : I.IsFinite w) :
    (formatHex I mode none w).flags = Flags.empty ∧
    parseHex I readMode (formatHex I mode none w).value = some (Result.pure w) :=
  formatHex_roundtrip I mode none w readMode hf (by simp [places]; omega)

end FP.IEEE.Software
