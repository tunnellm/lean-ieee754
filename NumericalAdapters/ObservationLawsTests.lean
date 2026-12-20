import NumericalAdapters.ObservationLaws

namespace NumericalAdapters.ObservationLawsTests
open Observation

private inductive Word where
  | negZero | subnormal | normal | negInfinity | signaling | quiet

private def category : Word → Class
  | .negZero => .zero
  | .subnormal => .subnormal
  | .normal => .normal
  | .negInfinity => .infinity
  | .signaling | .quiet => .nan

private noncomputable def value : Word → ℝ
  | .subnormal => 1
  | .normal => -2
  | _ => 0

private def negative : Word → Bool
  | .negZero | .normal | .negInfinity | .signaling => true
  | .subnormal | .quiet => false

private def kind : Word → Option Bool
  | .signaling => some true
  | .quiet => some false
  | _ => none

private def referencePayload : Word → Option Nat
  | .signaling => some 5
  | .quiet => some 3
  | _ => none

private noncomputable def referenceRead : Word → Observation Nat
  | .negZero => .zero true
  | .subnormal => .subnormal 1
  | .normal => .normal (-2)
  | .negInfinity => .infinity true
  | .signaling => .nan true true 5
  | .quiet => .nan false false 3

private theorem classifies : Classifies referenceRead category := by intro w; cases w <;> rfl

private theorem signAgrees : SignAgrees referenceRead negative := by
  intro w
  cases w <;> norm_num [referenceRead, negative, Negative]

private noncomputable def reader : Reader Word Nat (finiteDecode category value) :=
  Reader.ofLaws classifies (by intro w hw; cases w <;> simp_all [category] <;> rfl) (fun _ => rfl)

example : reader.read .negZero = .zero true :=
  (classifies.signedZero_iff signAgrees .negZero true).mpr ⟨rfl, rfl⟩

example : reader.read .negInfinity = .infinity true :=
  (classifies.infinity_iff signAgrees .negInfinity true).mpr ⟨rfl, rfl⟩

example : NaNKindAgrees reader.read kind := by intro w; cases w <;> rfl
example : NaNPayloadAgrees reader.read referencePayload := by intro w; cases w <;> rfl

example : (reader.read .normal).toReal? = some (-2) := reader.agrees _
example : (reader.read .negZero).toReal? = some 0 := reader.agrees _
example : (reader.read .negInfinity).toReal? = none := reader.agrees _
example : (reader.read .signaling).toReal? = none := reader.agrees _

private noncomputable def lossy : Reader Word Nat (finiteDecode category value) where
  read
    | .negZero => .zero false
    | .subnormal => .normal 1
    | .normal => .normal (-2)
    | .negInfinity => .nan false false 0
    | .signaling => .nan true false 5
    | .quiet => .nan false false 0
  agrees w := by cases w <;> rfl

example (w : Word) : (lossy.read w).toReal? = (reader.read w).toReal? :=
  (lossy.agrees w).trans (reader.agrees w).symm

example : ¬ Classifies lossy.read category := by
  intro h
  have bad : Class.normal = .subnormal := h .subnormal
  cases bad

example : ¬ SignAgrees lossy.read negative := by
  intro h
  have bad : false = true := (h .negZero).mpr rfl
  cases bad

example : lossy.read .negInfinity ≠ .infinity true := by
  change (Observation.nan false false 0 : Observation Nat) ≠ Observation.infinity true
  simp

example : ¬ NaNKindAgrees lossy.read kind := by
  intro h
  have bad : some false = some true := h .signaling
  cases bad

example : ¬ NaNPayloadAgrees lossy.read referencePayload := by
  intro h
  have bad : some 0 = some 3 := h .quiet
  cases bad

private def correctEncoding : Encoding Bool Bool := ⟨id, id, fun _ => rfl⟩
private def swappedEncoding : Encoding Bool Bool := ⟨Bool.not, Bool.not, Bool.not_not⟩

example : correctEncoding.Agrees id := fun _ => rfl
example : ¬ swappedEncoding.Agrees id := by
  intro h
  have bad : true = false := h false
  cases bad

/-- A signed-zero reader fixes the numerical value for either raw word,
regardless of which invertible encoding a supplier reports. -/
example (w : Bool) :
    (Observation.zero (correctEncoding.encode w) : Observation Unit).toReal? =
      (Observation.zero (swappedEncoding.encode w) : Observation Unit).toReal? := rfl

private def candidate : Nat → Option (NaNData Nat)
  | 1 => some ⟨false, false, 3⟩
  | 2 => some ⟨true, true, 5⟩
  | 3 => some ⟨false, true, 7⟩
  | 4 => some ⟨true, false, 13⟩
  | _ => none

example : firstSignalingElseQuiet candidate [0, 1, 2, 3, 2] = some 2 := by decide +kernel
example : firstSignalingElseQuiet candidate [0, 1, 4] = some 1 := by decide +kernel
example : firstSignalingElseQuiet candidate [0] = none := by decide +kernel
example : firstSignalingElseQuiet candidate [] = none := by decide +kernel

private def operands (_ : Unit) : List Nat := [1, 2, 3]
private def guard (_ : Unit) : Prop := True

example : ¬ SelectsNaNOn (fun _ => some 1) operands (firstSignalingElseQuiet candidate) guard := by
  intro h
  have bad : some 1 = some 2 := h () trivial
  cases bad

private def choose (_ : Unit) : Option Nat := some 2

private theorem selects : SelectsNaNOn choose operands (firstSignalingElseQuiet candidate) guard :=
  fun _ _ => rfl

private def selected (s : Unit) : Option (NaNData Nat) := (choose s).bind candidate

private def narrow (p : Nat) : Fin 4 := ⟨p % 4, Nat.mod_lt _ (by decide)⟩

private def result (_ : Unit) : Observation (Fin 4) := .nan true false 1
private def unquiet (_ : Unit) : Observation (Fin 4) := .nan true true 1
private def wrongPayload (_ : Unit) : Observation (Fin 4) := .nan true false 2

private theorem selected_eq (s : Unit) : selected s = some ⟨true, true, 5⟩ := rfl

private theorem quiets : QuietsNaNOn selected result guard := by
  intro s _ n hn
  rw [selected_eq s] at hn
  cases hn
  rfl

private theorem transforms : TransformsPayloadOn selected result narrow guard := by
  intro s _ n hn
  rw [selected_eq s] at hn
  cases hn
  rfl

example : result () = .nan true false (narrow 5) :=
  selects.result quiets transforms trivial (n := ⟨true, true, 5⟩) rfl Iff.rfl

example : TransformsPayloadOn selected unquiet narrow guard := by
  intro s hs n hn
  exact transforms s hs n hn

example : QuietsNaNOn selected wrongPayload guard := by
  intro s hs n hn
  exact quiets s hs n hn

example : ¬ QuietsNaNOn selected unquiet guard := by
  intro h
  have bad : some true = some false := h () trivial _ (selected_eq ())
  cases bad

example : ¬ TransformsPayloadOn selected wrongPayload narrow guard := by
  intro h
  have bad : some (2 : Fin 4) = some 1 := h () trivial _ (selected_eq ())
  have unequal : some (2 : Fin 4) ≠ some 1 := by decide +kernel
  exact unequal bad

example : (result ()).toReal? = (unquiet ()).toReal? ∧
    (result ()).toReal? = (wrongPayload ()).toReal? := ⟨rfl, rfl⟩

end NumericalAdapters.ObservationLawsTests

/-- info: 'NumericalAdapters.Observation.Classifies.signedZero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Observation.Classifies.signedZero_iff

/-- info: 'NumericalAdapters.Observation.Classifies.infinity_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Observation.Classifies.infinity_iff

/-- info: 'NumericalAdapters.Observation.Classifies.finiteProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Observation.Classifies.finiteProjection

/-- info: 'NumericalAdapters.Observation.Reader.ofLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Observation.Reader.ofLaws

/-- info: 'NumericalAdapters.Observation.Encoding.Agrees.eq_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Observation.Encoding.Agrees.eq_iff

/-- info: 'NumericalAdapters.Observation.firstSignalingElseQuiet_eq_some_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Observation.firstSignalingElseQuiet_eq_some_iff

/-- info: 'NumericalAdapters.Observation.firstSignalingElseQuiet_eq_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Observation.firstSignalingElseQuiet_eq_none_iff

/-- info: 'NumericalAdapters.Observation.SelectsNaNOn.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Observation.SelectsNaNOn.result
