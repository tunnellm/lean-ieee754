import FP.IEEE.Software.Comparison
import FP.IEEE.Software.Sign

/-! Comparison names, ten-way classification and quiet sign operations.
The four outcomes are independent of exception signaling. -/
namespace FP.IEEE.Software
open Interchange

inductive Predicate where
  | equal | notEqual | greater | greaterEqual | less | lessEqual
  | notGreater | lessUnordered | notLess | greaterUnordered | ordered | unordered
  deriving DecidableEq, Repr

namespace Predicate

def relation : Predicate → Relation
  | .equal => .eq
  | .notEqual => .ne
  | .greater => .gt
  | .greaterEqual => .ge
  | .less => .lt
  | .lessEqual => .le
  | .notGreater => .unorderedLessEqual
  | .lessUnordered => .unorderedLess
  | .notLess => .unorderedGreaterEqual
  | .greaterUnordered => .unorderedGreater
  | .ordered => .ordered
  | .unordered => .isUnordered

def truth (o : Option Ordering) : Predicate → Bool
  | .equal => o == some .eq
  | .notEqual => o != some .eq
  | .greater => o == some .gt
  | .greaterEqual => o == some .gt || o == some .eq
  | .less => o == some .lt
  | .lessEqual => o == some .lt || o == some .eq
  | .notGreater => o != some .gt
  | .lessUnordered => o == some .lt || o.isNone
  | .notLess => o != some .lt
  | .greaterUnordered => o == some .gt || o.isNone
  | .ordered => o.isSome
  | .unordered => o.isNone

theorem table (p : Predicate) (o : Option Ordering) :
    p.relation.holds o = p.truth o := by
  cases o with
  | none => cases p <;> rfl
  | some o => cases o <;> cases p <;> rfl

/-- Both modes are available for the full table, including the two
orderedness tests required only in quiet form. -/
def test (p : Predicate) (m : ComparisonMode) (I J : Interchange) (a : I.Word) (b : J.Word) :=
  compare I J m p.relation a b

theorem result (p : Predicate) (m : ComparisonMode) (I J : Interchange)
    (a : I.Word) (b : J.Word) :
    let r := p.test m I J a b
    r.value = p.truth (compareDatum (Datum.decode I a) (Datum.decode J b)) ∧
    ∀ e, r.flags e = true ↔ e = .invalid ∧
      ((isSignaling I a || isSignaling J b) = true ∨
       m = .signaling ∧ (isNaN I a || isNaN J b) = true) := by
  refine ⟨table _ _, ?_⟩
  intro e
  have hs {F : Interchange} (x : F.Word) : isSignaling F x = true → isNaN F x = true := by
    unfold isSignaling isNaN
    cases Datum.decode F x <;> simp [Datum.isSignaling, Datum.isNaN]
  have ha := hs (F := I) a
  have hb := hs (F := J) b
  unfold isSignaling isNaN at ha hb
  cases m <;> simp [test, compare, comparisonInvalid, isSignaling, isNaN]
  exact fun _ => Or.imp ha hb

end Predicate

theorem compare_infinity_finite {I J : Interchange} (s : Bool) (d : Datum J) (x : ℚ)
    (hd : d.toRat? = some x) :
    compareDatum (Datum.infinity (I := I) s) d = some (if s then .lt else .gt) ∧
    compareDatum d (Datum.infinity (I := I) s) = some (if s then .gt else .lt) := by
  simp only [compareDatum, orderedValue_of_toRat d x hd]
  cases s <;> simp [orderedValue, compareOfLessAndEq]

theorem compare_infinities (I J : Interchange) (s t : Bool) :
    compareDatum (Datum.infinity (I := I) s) (Datum.infinity (I := J) t) =
      some (if s = t then .eq else if s then .lt else .gt) := by
  cases s <;> cases t <;> simp [compareDatum, orderedValue, compareOfLessAndEq]

def fieldClass {I : Interchange} (f : Fields I) : Datum.Class :=
  if f.exponent = BitVec.allOnes _ then
    if f.fraction = 0 then if f.negative then .negativeInfinity else .positiveInfinity
    else if I.quietBit f.fraction then .quietNaN else .signalingNaN
  else if f.exponent = 0 then
    if f.fraction = 0 then if f.negative then .negativeZero else .positiveZero
    else if f.negative then .negativeSubnormal else .positiveSubnormal
  else if f.negative then .negativeNormal else .positiveNormal

theorem classification (I : Interchange) (w : I.Word) :
    classify I w = fieldClass (Fields.unpack I w) := by
  unfold classify Datum.decode Datum.ofFields fieldClass
  split_ifs <;> simp_all [Datum.classify]

theorem queries (I : Interchange) (w : I.Word) :
    let c := classify I w
    (isZero I w = true ↔ c = .negativeZero ∨ c = .positiveZero) ∧
    (isNormal I w = true ↔ c = .negativeNormal ∨ c = .positiveNormal) ∧
    (isSubnormal I w = true ↔ c = .negativeSubnormal ∨ c = .positiveSubnormal) ∧
    (isInfinite I w = true ↔ c = .negativeInfinity ∨ c = .positiveInfinity) ∧
    (isNaN I w = true ↔ c = .quietNaN ∨ c = .signalingNaN) ∧
    (isSignaling I w = true ↔ c = .signalingNaN) ∧
    (isFinite I w = true ↔ (isNormal I w || isSubnormal I w || isZero I w) = true) ∧
    isSignMinus I w = (Datum.decode I w).fields.negative ∧
    isCanonical I w = true ∧ (Datum.decode I w).encode = w ∧ radix I = 2 := by
  have hs : isSignMinus I w = (Datum.decode I w).fields.negative := by
    simp [isSignMinus,Datum.decode]
  simp only [hs, Datum.encode_decode, isCanonical, radix, classify, isZero, isNormal,
    isSubnormal, isInfinite, isNaN, isSignaling, isFinite]
  cases Datum.decode I w <;>
    simp [Datum.classify, Datum.isZero, Datum.isNormal, Datum.isSubnormal, Datum.isInfinite,
      Datum.isNaN, Datum.isSignaling, Datum.isFinite] <;> split <;> simp

theorem sign_words (I : Interchange) [I.Valid] (w s : I.Word) :
    let d := Datum.decode I w
    copy I w = Result.pure w ∧
    negate I w = Result.pure (d.withSign (!I.negative w)).encode ∧
    abs I w = Result.pure (d.withSign false).encode ∧
    copySign I w s = Result.pure (d.withSign (I.negative s)).encode := by
  simp [copy, negate, abs, copySign, Datum.encode, Datum.decode]

end FP.IEEE.Software
