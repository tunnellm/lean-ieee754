import FP.IEEE.Software.DecimalFormatting
import FP.IEEE.Software.HexFormatting

/-! Payload-free NaN output for decimal and hexadecimal interchange text. -/
namespace FP.IEEE.Software
open Interchange Text

/-- Lowercase NaN text, with a minus sign for a negative datum. -/
def renderBasicNaN (negative signaling : Bool) : String :=
  String.ofList (renderSign negative (if signaling then "snan".toList else "nan".toList))

private theorem renderBasicNaN_grammar (negative signaling : Bool) :
    ∃ body, Sign (renderBasicNaN negative signaling).toList negative body ∧
      SpecialBody body (.nan signaling 0) := by
  cases signaling
  · refine ⟨"nan".toList, ?_, LowerSpecial.nan [] 0 .omitted⟩
    simpa [renderBasicNaN] using
      renderSign_sign negative "nan".toList (by decide +kernel) (by decide +kernel)
  · refine ⟨"snan".toList, ?_, LowerSpecial.snan [] 0 .omitted⟩
    simpa [renderBasicNaN] using
      renderSign_sign negative "snan".toList (by decide +kernel) (by decide +kernel)

/-- Decimal formatting with bare NaN names and clear formatting flags for NaNs. -/
def formatDecimalBasic (I : Interchange) (mode : RoundingMode) (digits : Nat) (w : I.Word) :
    Result String :=
  let d := Datum.decode I w
  if d.isNaN then Result.pure (renderBasicNaN (I.negative w) d.isSignaling)
  else formatDecimal I mode digits w

/-- Hexadecimal formatting with bare NaN names and clear formatting flags for NaNs. -/
def formatHexBasic (I : Interchange) (mode : RoundingMode) (precision : Option Nat) (w : I.Word) :
    Result String :=
  let d := Datum.decode I w
  if d.isNaN then Result.pure (renderBasicNaN (I.negative w) d.isSignaling)
  else formatHex I mode precision w

abbrev formatDecimalBasic32 := formatDecimalBasic fp32
abbrev formatDecimalBasic64 := formatDecimalBasic fp64
abbrev formatHexBasic32 := formatHexBasic fp32
abbrev formatHexBasic64 := formatHexBasic fp64

theorem formatDecimalBasic_nan (I : Interchange) (mode : RoundingMode) (digits : Nat)
    (w : I.Word) (h : isNaN I w = true) :
    formatDecimalBasic I mode digits w =
      Result.pure (renderBasicNaN (I.negative w) (isSignaling I w)) := by
  simp [formatDecimalBasic, isSignaling, show (Datum.decode I w).isNaN = true from h]

theorem formatHexBasic_nan (I : Interchange) (mode : RoundingMode) (precision : Option Nat)
    (w : I.Word) (h : isNaN I w = true) :
    formatHexBasic I mode precision w =
      Result.pure (renderBasicNaN (I.negative w) (isSignaling I w)) := by
  simp [formatHexBasic, isSignaling, show (Datum.decode I w).isNaN = true from h]

theorem formatDecimalBasic_of_not_nan (I : Interchange) (mode : RoundingMode) (digits : Nat)
    (w : I.Word) (h : isNaN I w = false) :
    formatDecimalBasic I mode digits w = formatDecimal I mode digits w := by
  simp [formatDecimalBasic, show (Datum.decode I w).isNaN = false from h]

theorem formatHexBasic_of_not_nan (I : Interchange) (mode : RoundingMode) (precision : Option Nat)
    (w : I.Word) (h : isNaN I w = false) :
    formatHexBasic I mode precision w = formatHex I mode precision w := by
  simp [formatHexBasic, show (Datum.decode I w).isNaN = false from h]

private theorem basicNaN_fits (I : Interchange) (signaling : Bool) :
    (Special.nan signaling 0).Fits I := by
  show 0 < 2 ^ (I.format.fractionBits - 1)
  positivity

/-- A basic NaN text round trip preserves the sign and returns the zero-payload
quiet NaN. Only parsing the signaling name raises invalid. -/
theorem parse_formatDecimalBasic_nan (I : Interchange) [I.Valid]
    (fmt parse : RoundingMode) (digits : Nat) (w : I.Word) (h : isNaN I w = true) :
    parseDecimal I parse (formatDecimalBasic I fmt digits w).value =
      some ⟨(makeQuietNaN I (I.negative w) 0).encode,
        if isSignaling I w then Flags.singleton .invalid else Flags.empty⟩ := by
  rw [formatDecimalBasic_nan I fmt digits w h]
  obtain ⟨body, hs, hb⟩ := renderBasicNaN_grammar (I.negative w) (isSignaling I w)
  exact parseDecimal_of_special I parse ⟨body, hs, .special _ _ hb⟩ (basicNaN_fits I _)

/-- Hexadecimal basic NaN text has the same word and flag behavior. -/
theorem parse_formatHexBasic_nan (I : Interchange) [I.Valid]
    (fmt parse : RoundingMode) (precision : Option Nat) (w : I.Word) (h : isNaN I w = true) :
    parseHex I parse (formatHexBasic I fmt precision w).value =
      some ⟨(makeQuietNaN I (I.negative w) 0).encode,
        if isSignaling I w then Flags.singleton .invalid else Flags.empty⟩ := by
  rw [formatHexBasic_nan I fmt precision w h]
  obtain ⟨body, hs, hb⟩ := renderBasicNaN_grammar (I.negative w) (isSignaling I w)
  exact parseHex_of_special I parse ⟨body, hs, .special _ _ hb⟩ (basicNaN_fits I _)

/-- The word returned by parsing a bare NaN name has the specified sign,
quiet class, and zero diagnostic payload. -/
theorem basicNaN_word_spec (I : Interchange) [I.Valid] (negative : Bool) :
    let w := (makeQuietNaN I negative 0).encode
    let d := Datum.decode I w
    d.classify = .quietNaN ∧ I.negative w = negative ∧
      (I.payload d.fields.fraction).toNat = 0 := by
  obtain ⟨hc, _, hp, _⟩ := specialResult_nan I negative false 0 (basicNaN_fits I false)
  exact ⟨hc, by simp [makeQuietNaN, Datum.encode, Datum.fields], hp⟩

end FP.IEEE.Software
