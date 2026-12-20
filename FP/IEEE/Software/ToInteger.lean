import FP.IEEE.Spec.ToInteger
import FP.IEEE.Software.IntegralRounding

/-! Width-parametric floating-to-integer conversion with actual integer words. -/
namespace FP.IEEE.Software
open Interchange

private def invalidToBits (w : ℕ) (n : ℤ) : Result (BitVec w) :=
  ⟨BitVec.ofInt w n, Flags.singleton .invalid⟩

private def finiteToBits (kind : IntegerKind) (w : ℕ) (reportInexact : Bool)
    (mode : RoundingMode) (q : ℚ) : Result (BitVec w) :=
  let selected := roundIntWithInexact mode q
  let n := selected.1
  if n < kind.lower w then invalidToBits w (kind.lower w)
  else if kind.upper w < n then invalidToBits w (kind.upper w)
  else ⟨BitVec.ofInt w n, if reportInexact && selected.2 then Flags.singleton .inexact
    else Flags.empty⟩

private def convertToBits (I : Interchange) (kind : IntegerKind) (w : ℕ)
    (reportInexact : Bool) (mode : RoundingMode) (a : I.Word) : Result (BitVec w) :=
  match Datum.decode I a with
  | .infinity negative =>
    invalidToBits w (if negative then kind.lower w else kind.upper w)
  | .quietNaN .. | .signalingNaN .. => invalidToBits w 0
  | d => finiteToBits kind w reportInexact mode d.fields.rationalValue

/-- Convert in an explicit direction with inexact reporting suppressed.
Invalid is raised for nonfinite inputs and out-of-range rounded integers. -/
def toBits (I : Interchange) (kind : IntegerKind) (w : ℕ)
    (mode : RoundingMode) (a : I.Word) : Result (BitVec w) :=
  convertToBits I kind w false mode a

/-- Convert in an explicit direction and signal inexact when the valid result
differs from the finite input. -/
def toBitsExact (I : Interchange) (kind : IntegerKind) (w : ℕ)
    (mode : RoundingMode) (a : I.Word) : Result (BitVec w) :=
  convertToBits I kind w true mode a

abbrev toBitsTiesToEven (I : Interchange) (kind : IntegerKind) (w : ℕ) :=
  toBits I kind w .nearestEven

abbrev toBitsTiesToAway (I : Interchange) (kind : IntegerKind) (w : ℕ) :=
  toBits I kind w .nearestAway

abbrev toBitsTowardZero (I : Interchange) (kind : IntegerKind) (w : ℕ) :=
  toBits I kind w .towardZero

abbrev toBitsTowardPositive (I : Interchange) (kind : IntegerKind) (w : ℕ) :=
  toBits I kind w .towardPositive

abbrev toBitsTowardNegative (I : Interchange) (kind : IntegerKind) (w : ℕ) :=
  toBits I kind w .towardNegative

abbrev toBitsExactTiesToEven (I : Interchange) (kind : IntegerKind) (w : ℕ) :=
  toBitsExact I kind w .nearestEven

abbrev toBitsExactTiesToAway (I : Interchange) (kind : IntegerKind) (w : ℕ) :=
  toBitsExact I kind w .nearestAway

abbrev toBitsExactTowardZero (I : Interchange) (kind : IntegerKind) (w : ℕ) :=
  toBitsExact I kind w .towardZero

abbrev toBitsExactTowardPositive (I : Interchange) (kind : IntegerKind) (w : ℕ) :=
  toBitsExact I kind w .towardPositive

abbrev toBitsExactTowardNegative (I : Interchange) (kind : IntegerKind) (w : ℕ) :=
  toBitsExact I kind w .towardNegative

private theorem zero_in_range (kind : IntegerKind) (w : ℕ) :
    kind.lower w ≤ 0 ∧ (0 : ℤ) ≤ kind.upper w := by
  have hz : kind.value (0 : BitVec w) = 0 := by cases kind <;> simp [IntegerKind.value]
  simpa only [hz] using kind.bounds (0 : BitVec w)

private theorem invalidToBits_spec (kind : IntegerKind) {w : ℕ} {n : ℤ}
    (lo : kind.lower w ≤ n) (hi : n ≤ kind.upper w) :
    Spec.ToIntegerResult kind n (· = .invalid) (invalidToBits w n) :=
  ⟨kind.value_ofInt lo hi, fun _ => decide_eq_true_iff⟩

private theorem finiteToBits_spec (kind : IntegerKind) (w : ℕ) (reportInexact : Bool)
    (mode : RoundingMode) (q : ℚ) :
    Spec.FiniteToInteger kind reportInexact mode (q : ℝ)
      (finiteToBits kind w reportInexact mode q) := by
  have hlohi := (zero_in_range kind w).1.trans (zero_in_range kind w).2
  obtain ⟨hn, hdiff⟩ := roundIntWithInexact_spec mode q
  simp only [Spec.FiniteToInteger, ← hn, finiteToBits]
  split_ifs with hlo hhi hreport
  · rw [max_eq_left hlo.le, min_eq_right hlohi]
    refine ⟨kind.value_ofInt le_rfl hlohi, fun e => ?_⟩
    cases e <;> simp [invalidToBits, Flags.singleton, hlo, not_le_of_gt hlo]
  · have hnlo := le_of_not_gt hlo
    rw [max_eq_right hnlo, min_eq_left hhi.le]
    refine ⟨kind.value_ofInt hlohi le_rfl, fun e => ?_⟩
    cases e <;> simp [invalidToBits, Flags.singleton, hhi, not_le_of_gt hhi]
  · have hnlo := le_of_not_gt hlo
    have hnhi := le_of_not_gt hhi
    rw [max_eq_right hnlo, min_eq_right hnhi]
    refine ⟨kind.value_ofInt hnlo hnhi, fun e => ?_⟩
    cases e <;> simp_all [Flags.singleton, Bool.and_eq_true]
  · have hnlo := le_of_not_gt hlo
    have hnhi := le_of_not_gt hhi
    rw [max_eq_right hnlo, min_eq_right hnhi]
    refine ⟨kind.value_ofInt hnlo hnhi, fun e => ?_⟩
    cases e <;> simp_all [Flags.empty, Bool.and_eq_true]

private theorem convertToBits_spec (I : Interchange) (kind : IntegerKind) (w : ℕ)
    (reportInexact : Bool) (mode : RoundingMode) (a : I.Word) :
    Spec.ToInteger I kind reportInexact mode a (convertToBits I kind w reportInexact mode a) := by
  have ⟨hlo, hhi⟩ := zero_in_range kind w
  have hcast : ((Datum.decode I a).fields.rationalValue : ℝ) = I.value a := by
    rw [Fields.rationalValue_cast, ← Datum.encode, Datum.encode_decode]
  cases hd : Datum.decode I a <;> simp only [Spec.ToInteger, convertToBits, hd] at *
  case infinity negative =>
    cases negative
    · exact invalidToBits_spec kind (hlo.trans hhi) le_rfl
    · exact invalidToBits_spec kind le_rfl (hlo.trans hhi)
  case quietNaN => exact invalidToBits_spec kind hlo hhi
  case signalingNaN => exact invalidToBits_spec kind hlo hhi
  all_goals rw [← hcast]; exact finiteToBits_spec kind w reportInexact mode _

/-- All words, in every explicit direction, satisfy the quiet conversion contract. -/
theorem toBits_spec (I : Interchange) (kind : IntegerKind) (w : ℕ)
    (mode : RoundingMode) (a : I.Word) :
    Spec.ToInteger I kind false mode a (toBits I kind w mode a) :=
  convertToBits_spec I kind w false mode a

/-- All words, in every explicit direction, satisfy the exact-reporting contract. -/
theorem toBitsExact_spec (I : Interchange) (kind : IntegerKind) (w : ℕ)
    (mode : RoundingMode) (a : I.Word) :
    Spec.ToInteger I kind true mode a (toBitsExact I kind w mode a) :=
  convertToBits_spec I kind w true mode a

theorem toBits_iff (I : Interchange) (kind : IntegerKind) (w : ℕ)
    (mode : RoundingMode) (a : I.Word) (r : Result (BitVec w)) :
    Spec.ToInteger I kind false mode a r ↔ r = toBits I kind w mode a := by
  refine ⟨fun h => h.unique (toBits_spec I kind w mode a), ?_⟩
  rintro rfl
  exact toBits_spec I kind w mode a

theorem toBitsExact_iff (I : Interchange) (kind : IntegerKind) (w : ℕ)
    (mode : RoundingMode) (a : I.Word) (r : Result (BitVec w)) :
    Spec.ToInteger I kind true mode a r ↔ r = toBitsExact I kind w mode a := by
  refine ⟨fun h => h.unique (toBitsExact_spec I kind w mode a), ?_⟩
  rintro rfl
  exact toBitsExact_spec I kind w mode a

end FP.IEEE.Software
