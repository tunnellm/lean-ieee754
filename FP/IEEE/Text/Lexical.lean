import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Ring

/-! Shared ASCII syntax for the decimal and hexadecimal interchange languages. -/
namespace FP.IEEE.Text

inductive Radix where
  | decimal | hexadecimal
  deriving DecidableEq

def Radix.base : Radix → Nat
  | .decimal => 10
  | .hexadecimal => 16

/-- Digit alphabets, expressed as ASCII code point ranges. -/
def Digit (r : Radix) (c : Char) : Prop :=
  ('0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat) ∨
  (r = .hexadecimal ∧
    (('a'.toNat ≤ c.toNat ∧ c.toNat ≤ 'f'.toNat) ∨
     ('A'.toNat ≤ c.toNat ∧ c.toNat ≤ 'F'.toNat)))

instance (r : Radix) (c : Char) : Decidable (Digit r c) :=
  inferInstanceAs (Decidable (_ ∨ _))

def Digits (r : Radix) (cs : List Char) : Prop := ∀ c ∈ cs, Digit r c

/-- Numerical value at a digit position. Only used on the declared alphabet. -/
def digitValue (c : Char) : Nat :=
  if c.toNat ≤ '9'.toNat then c.toNat - '0'.toNat
  else if c.toNat ≤ 'F'.toNat then c.toNat - 'A'.toNat + 10
  else c.toNat - 'a'.toNat + 10

/-- Evaluate digits in their written order by Horner's rule. -/
def digitsValue (r : Radix) (cs : List Char) : Nat :=
  cs.foldl (fun n c => n * r.base + digitValue c) 0

theorem digitsValue_append (r : Radix) (xs ys : List Char) :
    digitsValue r (xs ++ ys) = digitsValue r xs * r.base ^ ys.length + digitsValue r ys := by
  induction ys using List.reverseRecOn with
  | nil => simp [digitsValue]
  | append_singleton ys c ih =>
    simp only [← List.append_assoc, digitsValue, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    simp only [List.length_append, List.length_singleton, pow_succ]
    rw [ih]
    ring

def scanDigits (r : Radix) (cs : List Char) : List Char × List Char :=
  cs.span (fun c => decide (Digit r c))

def StopsDigits (r : Radix) : List Char → Prop
  | [] => True
  | c :: _ => ¬ Digit r c

/-- The scanned prefix consists of digits and ends at the first other character. -/
theorem scanDigits_iff {r : Radix} {cs ds rest : List Char} :
    scanDigits r cs = (ds, rest) ↔ cs = ds ++ rest ∧ Digits r ds ∧ StopsDigits r rest := by
  let p : Char → Bool := fun c => decide (Digit r c)
  change cs.span p = (ds, rest) ↔ _
  rw [List.span_eq_takeWhile_dropWhile]
  constructor
  · intro h
    obtain ⟨hl, hr⟩ := Prod.mk.inj h
    refine ⟨by rw [← hl, ← hr, List.takeWhile_append_dropWhile], ?_, ?_⟩
    · intro c hc
      rw [← hl] at hc
      exact of_decide_eq_true ((List.all_eq_true.mp List.all_takeWhile) c hc)
    · rw [← hr]
      generalize hh : cs.dropWhile p = rs
      cases rs with
      | nil => trivial
      | cons c rs =>
        have hn := List.head?_dropWhile_not p cs
        simp [hh, p] at hn
        exact hn
  · rintro ⟨rfl, hd, hs⟩
    have hp : ∀ c ∈ ds, p c = true := fun c hc => decide_eq_true (hd c hc)
    rw [List.takeWhile_append_of_pos hp, List.dropWhile_append_of_pos hp]
    cases rest with
    | nil => simp
    | cons c rs =>
      have hn : ¬ p c = true := by simpa [p, StopsDigits] using hs
      simp [hn]

/-- Optional ASCII sign. The unsigned production starts with neither sign character. -/
inductive Sign : List Char → Bool → List Char → Prop where
  | minus (cs) : Sign ('-' :: cs) true cs
  | plus (cs) : Sign ('+' :: cs) false cs
  | bare (cs) (hm : cs.head? ≠ some '-') (hp : cs.head? ≠ some '+') : Sign cs false cs

def scanSign (cs : List Char) : Bool × List Char :=
  if cs.head? = some '-' then (true, cs.tail)
  else if cs.head? = some '+' then (false, cs.tail)
  else (false, cs)

theorem scanSign_iff {cs body : List Char} {negative : Bool} :
    scanSign cs = (negative, body) ↔ Sign cs negative body := by
  constructor
  · unfold scanSign
    split <;> rename_i hm
    · intro h
      cases cs with
      | nil => simp at hm
      | cons c cs =>
        have : c = '-' := by simpa using hm
        subst c
        cases h
        exact .minus _
    · split <;> rename_i hp
      · intro h
        cases cs with
        | nil => simp at hp
        | cons c cs =>
          have : c = '+' := by simpa using hp
          subst c
          cases h
          exact .plus _
      · intro h
        cases h
        exact .bare _ hm hp
  · intro h
    cases h <;> simp_all [scanSign]

/-- A nonempty, unsigned decimal digit sequence. -/
def parseUnsignedDecimal (cs : List Char) : Option Nat :=
  if !cs.isEmpty && cs.all (fun c => decide (Digit .decimal c)) then
    some (digitsValue .decimal cs)
  else none

theorem parseUnsignedDecimal_iff {cs : List Char} {n : Nat} :
    parseUnsignedDecimal cs = some n ↔ cs ≠ [] ∧ Digits .decimal cs ∧ digitsValue .decimal cs = n := by
  simp [parseUnsignedDecimal, Digits, List.all_eq_true, and_assoc]

def signedInt (negative : Bool) (n : Nat) : Int :=
  if negative then -(n : Int) else n

def SignedDecimal (cs : List Char) (n : Int) : Prop :=
  ∃ negative ds, Sign cs negative ds ∧ ds ≠ [] ∧ Digits .decimal ds ∧
    signedInt negative (digitsValue .decimal ds) = n

def parseSignedDecimal (cs : List Char) : Option Int := do
  let (negative, body) := scanSign cs
  let n ← parseUnsignedDecimal body
  return signedInt negative n

theorem parseSignedDecimal_iff {cs : List Char} {n : Int} :
    parseSignedDecimal cs = some n ↔ SignedDecimal cs n := by
  unfold parseSignedDecimal SignedDecimal
  obtain ⟨negative, body, hs⟩ : ∃ negative body, scanSign cs = (negative, body) :=
    ⟨_, _, Prod.eta _ |>.symm⟩
  rw [hs]
  change (parseUnsignedDecimal body).bind (fun k => some (signedInt negative k)) = some n ↔ _
  simp only [Option.bind_eq_some_iff, ← scanSign_iff, hs, Prod.mk.injEq, Option.some.injEq,
    parseUnsignedDecimal_iff]
  constructor
  · rintro ⟨_, ⟨hne, hd, rfl⟩, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, hne, hd, rfl⟩
  · rintro ⟨_, _, ⟨rfl, rfl⟩, hne, hd, rfl⟩
    exact ⟨_, ⟨hne, hd, rfl⟩, rfl⟩

/-- Required exponent consisting of a case-insensitive marker and a signed decimal integer.
Pass the lowercase marker (`'e'` or `'p'`). -/
inductive Exponent (marker : Char) : List Char → Int → Prop where
  | marked (c cs n) : c.toLower = marker → SignedDecimal cs n → Exponent marker (c :: cs) n

def parseExponent (marker : Char) : List Char → Option Int
  | [] => none
  | c :: cs => if c.toLower = marker then parseSignedDecimal cs else none

theorem parseExponent_iff {marker : Char} {cs : List Char} {n : Int} :
    parseExponent marker cs = some n ↔ Exponent marker cs n := by
  constructor
  · cases cs with
    | nil => simp [parseExponent]
    | cons c cs =>
      by_cases h : c.toLower = marker <;> simp [parseExponent, h, parseSignedDecimal_iff]
      exact .marked c cs n h
  · rintro ⟨c, cs, n, h, he⟩
    simp [parseExponent, h, parseSignedDecimal_iff, he]

/-- The coefficient before scaling, and the number of written fractional digits. -/
structure Coefficient where
  magnitude : Nat
  fractionalDigits : Nat
  deriving DecidableEq, Repr

/-- A radix significand followed by a delimiter. With a point, either side may
be empty, but there must be at least one digit overall. -/
inductive Significand (r : Radix) : List Char → Coefficient → List Char → Prop where
  | integer (whole rest) :
      Digits r whole → whole ≠ [] → StopsDigits r rest → rest.head? ≠ some '.' →
      Significand r (whole ++ rest) ⟨digitsValue r whole, 0⟩ rest
  | point (whole fraction rest) :
      Digits r whole → Digits r fraction → whole ≠ [] ∨ fraction ≠ [] → StopsDigits r rest →
      Significand r (whole ++ '.' :: (fraction ++ rest))
        ⟨digitsValue r (whole ++ fraction), fraction.length⟩ rest

theorem Significand.leading {r : Radix} {cs rest : List Char} {k : Coefficient}
    (h : Significand r cs k rest) :
    ∃ c, cs.head? = some c ∧ (Digit r c ∨ c = '.') := by
  cases h with
  | integer whole rest hd hn _ _ =>
    cases whole with
    | nil => exact (hn rfl).elim
    | cons c ds => exact ⟨c, rfl, Or.inl (hd c (by simp))⟩
  | point whole fraction rest hd _ _ _ =>
    cases whole with
    | nil => exact ⟨'.', rfl, Or.inr rfl⟩
    | cons c ds => exact ⟨c, rfl, Or.inl (hd c (by simp))⟩

def scanSignificand (r : Radix) (cs : List Char) : Option (Coefficient × List Char) :=
  let (whole, tail) := scanDigits r cs
  if tail.head? = some '.' then
    let (fraction, rest) := scanDigits r tail.tail
    if whole = [] ∧ fraction = [] then none
    else some (⟨digitsValue r (whole ++ fraction), fraction.length⟩, rest)
  else if whole = [] then none
  else some (⟨digitsValue r whole, 0⟩, tail)

theorem scanSignificand_iff {r : Radix} {cs rest : List Char} {k : Coefficient} :
    scanSignificand r cs = some (k, rest) ↔ Significand r cs k rest := by
  constructor
  · unfold scanSignificand
    obtain ⟨whole, tail, hscan⟩ : ∃ whole tail, scanDigits r cs = (whole, tail) :=
      ⟨_, _, Prod.eta _ |>.symm⟩
    rw [hscan]
    obtain ⟨rfl, hw, ht⟩ := scanDigits_iff.mp hscan
    dsimp only
    split <;> rename_i hp
    · cases tail with
      | nil => simp at hp
      | cons c xs =>
        have : c = '.' := by simpa using hp
        subst c
        obtain ⟨fraction, rs, hscan'⟩ : ∃ fraction rs, scanDigits r xs = (fraction, rs) :=
          ⟨_, _, Prod.eta _ |>.symm⟩
        simp only [List.tail_cons, hscan']
        obtain ⟨rfl, hf, hr⟩ := scanDigits_iff.mp hscan'
        by_cases he : whole = [] ∧ fraction = []
        · simp [he]
        · simp only [he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
          rintro ⟨rfl, rfl⟩
          exact .point _ _ _ hw hf (not_and_or.mp he) hr
    · by_cases he : whole = []
      · simp [he]
      · simp only [he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
        rintro ⟨rfl, rfl⟩
        exact .integer _ _ hw he ht hp
  · intro h
    cases h with
    | integer whole rest hw he hr hp =>
      have hscan := scanDigits_iff.mpr ⟨rfl, hw, hr⟩
      simp [scanSignificand, hscan, hp, he]
    | point whole fraction rest hw hf he hr =>
      have hstop : StopsDigits r ('.' :: (fraction ++ rest)) := by
        change ¬ Digit r '.'
        cases r <;> decide +kernel
      have hscan := scanDigits_iff.mpr ⟨rfl, hw, hstop⟩
      have hscan' := scanDigits_iff.mpr ⟨rfl, hf, hr⟩
      simp [scanSignificand, hscan, hscan', not_and_or.mpr he]

end FP.IEEE.Text
