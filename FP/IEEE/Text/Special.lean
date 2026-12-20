import FP.IEEE.Text.Lexical
import FP.IEEE.Software.NaN

/-! Shared special-value syntax and delivery for decimal and hexadecimal text. -/
namespace FP.IEEE.Text
open Interchange Software

inductive Special where
  | infinity
  | nan (signaling : Bool) (payload : Nat)
  deriving DecidableEq, Repr

/-- An omitted NaN suffix denotes payload zero. An explicit suffix encloses
a nonempty unsigned decimal digit sequence. -/
inductive NaNSuffix : List Char → Nat → Prop where
  | omitted : NaNSuffix [] 0
  | parentheses (digits) : digits ≠ [] → Digits .decimal digits →
      NaNSuffix ('(' :: (digits ++ [')'])) (digitsValue .decimal digits)

private def parseNaNSuffix : List Char → Option Nat
  | [] => some 0
  | c :: rest =>
    if c = '(' ∧ rest.getLast? = some ')' then parseUnsignedDecimal rest.dropLast else none

private theorem parseNaNSuffix_iff {cs : List Char} {p : Nat} :
    parseNaNSuffix cs = some p ↔ NaNSuffix cs p := by
  constructor
  · cases cs with
    | nil =>
      intro h
      cases h
      exact .omitted
    | cons c rest =>
      simp only [parseNaNSuffix]
      split <;> rename_i h
      · obtain ⟨rfl, hd⟩ := h
        obtain ⟨ds, rfl⟩ := List.getLast?_eq_some_iff.mp hd
        simp only [List.dropLast_append_cons, List.dropLast_singleton, List.append_nil,
          parseUnsignedDecimal_iff]
        rintro ⟨hne, hd, rfl⟩
        exact .parentheses _ hne hd
      · simp
  · intro h
    cases h with
    | omitted => rfl
    | parentheses ds hne hd =>
      simp [parseNaNSuffix, parseUnsignedDecimal_iff, hne, hd]

/-- Productions after ASCII case folding. -/
inductive LowerSpecial : List Char → Special → Prop where
  | inf : LowerSpecial "inf".toList .infinity
  | infinity : LowerSpecial "infinity".toList .infinity
  | nan (suffix p) : NaNSuffix suffix p → LowerSpecial ("nan".toList ++ suffix) (.nan false p)
  | snan (suffix p) : NaNSuffix suffix p → LowerSpecial ("snan".toList ++ suffix) (.nan true p)

def SpecialBody (cs : List Char) (v : Special) : Prop :=
  LowerSpecial (cs.map Char.toLower) v

theorem LowerSpecial.leading {cs : List Char} {v : Special} (h : LowerSpecial cs v) :
    cs.head? = some 'i' ∨ cs.head? = some 'n' ∨ cs.head? = some 's' := by
  cases h with
  | inf | infinity => exact Or.inl rfl
  | nan => exact Or.inr (Or.inl rfl)
  | snan => exact Or.inr (Or.inr rfl)

private def parseLowerSpecial (cs : List Char) : Option Special :=
  if cs = "inf".toList ∨ cs = "infinity".toList then some .infinity
  else if cs.take 3 = "nan".toList then (parseNaNSuffix (cs.drop 3)).map (Special.nan false)
  else if cs.take 4 = "snan".toList then (parseNaNSuffix (cs.drop 4)).map (Special.nan true)
  else none

private theorem parseLowerSpecial_iff {cs : List Char} {v : Special} :
    parseLowerSpecial cs = some v ↔ LowerSpecial cs v := by
  constructor
  · unfold parseLowerSpecial
    split <;> rename_i h
    · intro he
      cases he
      rcases h with rfl | rfl
      · exact .inf
      · exact .infinity
    · split <;> rename_i hn
      · simp only [Option.map_eq_some_iff, parseNaNSuffix_iff]
        rintro ⟨p, hp, rfl⟩
        rw [← List.take_append_drop 3 cs, hn]
        exact .nan _ _ hp
      · split <;> rename_i hs
        · simp only [Option.map_eq_some_iff, parseNaNSuffix_iff]
          rintro ⟨p, hp, rfl⟩
          rw [← List.take_append_drop 4 cs, hs]
          exact .snan _ _ hp
        · simp
  · intro h
    cases h with
    | inf => simp [parseLowerSpecial]
    | infinity => simp [parseLowerSpecial]
    | nan suffix p hp =>
      change parseLowerSpecial (['n', 'a', 'n'] ++ suffix) = _
      simp [parseLowerSpecial, show "inf".toList = ['i', 'n', 'f'] from rfl,
        show "infinity".toList = ['i', 'n', 'f', 'i', 'n', 'i', 't', 'y'] from rfl,
        parseNaNSuffix_iff.mpr hp]
    | snan suffix p hp =>
      change parseLowerSpecial (['s', 'n', 'a', 'n'] ++ suffix) = _
      simp [parseLowerSpecial, show "inf".toList = ['i', 'n', 'f'] from rfl,
        show "infinity".toList = ['i', 'n', 'f', 'i', 'n', 'i', 't', 'y'] from rfl,
        show "nan".toList = ['n', 'a', 'n'] from rfl, parseNaNSuffix_iff.mpr hp]

/-- Parse an unsigned special-value body, with mixed-case ASCII names. -/
def parseSpecial (cs : List Char) : Option Special :=
  let head := cs.head?.map Char.toLower
  if head = some 'i' ∨ head = some 'n' ∨ head = some 's' then
    parseLowerSpecial (cs.map Char.toLower)
  else none

theorem parseSpecial_iff {cs : List Char} {v : Special} :
    parseSpecial cs = some v ↔ SpecialBody cs v := by
  by_cases h : cs.head?.map Char.toLower = some 'i' ∨ cs.head?.map Char.toLower = some 'n' ∨
      cs.head?.map Char.toLower = some 's'
  · simp only [parseSpecial, h, ↓reduceIte, parseLowerSpecial_iff, SpecialBody]
  · simp only [parseSpecial, h, ↓reduceIte, reduceCtorEq, false_iff]
    intro hs
    have hl := LowerSpecial.leading hs
    rw [List.head?_map] at hl
    exact h hl

/-- A NaN payload occupies the fraction bits below the quiet bit. -/
def Special.Fits (I : Interchange) : Special → Prop
  | .infinity => True
  | .nan _ p => p < 2 ^ (I.format.fractionBits - 1)

/-- The complete special conversion result, for a fitting payload. Preserve
the sign and payload, and quiet a signaling NaN with only invalid raised. -/
def specialResult (I : Interchange) [I.Valid] (negative : Bool) : Special → Result I.Word
  | .infinity => Result.pure (Datum.infinity negative).encode
  | .nan signaling p =>
    ⟨(makeQuietNaN I negative (BitVec.ofNat _ p)).encode,
      if signaling then Flags.singleton .invalid else Flags.empty⟩

def deliverSpecial (I : Interchange) [I.Valid] (negative : Bool) (v : Special) :
    Option (Result I.Word) :=
  match v with
  | .infinity => some (specialResult I negative v)
  | .nan _ p =>
    if p < 2 ^ (I.format.fractionBits - 1) then some (specialResult I negative v) else none

theorem deliverSpecial_iff (I : Interchange) [I.Valid] (negative : Bool)
    (v : Special) (out : Result I.Word) :
    deliverSpecial I negative v = some out ↔ v.Fits I ∧ out = specialResult I negative v := by
  cases v with
  | infinity => simp [deliverSpecial, Special.Fits, eq_comm]
  | nan signaling p =>
    by_cases h : p < 2 ^ (I.format.fractionBits - 1) <;>
      simp [deliverSpecial, Special.Fits, h, eq_comm]

theorem specialResult_infinity (I : Interchange) [I.Valid] (s : Bool) :
    Datum.decode I (specialResult I s .infinity).value = .infinity s ∧
      (specialResult I s .infinity).flags = Flags.empty := by
  simp [specialResult, Result.pure]

theorem specialResult_nan (I : Interchange) [I.Valid] (s signaling : Bool) (p : Nat)
    (hp : (Special.nan signaling p).Fits I) :
    let out := specialResult I s (.nan signaling p)
    let datum := Datum.decode I out.value
    datum.classify = .quietNaN ∧ datum.fields.negative = s ∧
      (I.payload datum.fields.fraction).toNat = p ∧
      (∀ e, out.flags e = (signaling && decide (e = .invalid))) := by
  have hf : p < 2 ^ I.format.fractionBits :=
    hp.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have hpayload : (I.payload (quietFraction I (BitVec.ofNat _ p))).toNat = p := by
    rw [quietFraction_payload]
    simp [Interchange.payload, BitVec.extractLsb', Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hp]
  have hflags (e : Exception) :
      (if signaling then Flags.singleton .invalid else Flags.empty) e =
        (signaling && decide (e = .invalid)) := by
    cases signaling <;> simp [Flags.empty, Flags.singleton]
  simp [specialResult, makeQuietNaN, Datum.classify, Datum.fields, hpayload, hflags]

end FP.IEEE.Text
