import FP.IEEE.IntegerKind
import FP.IEEE.Spec.IntegralRounding

/-! Floating-to-integer conversion for the binding's clamping and NaN policy. -/
namespace FP.IEEE

namespace IntegerKind

/-- Encoding an in-range integer with `BitVec.ofInt` preserves its value. -/
theorem value_ofInt (kind : IntegerKind) {w : ℕ} {n : ℤ}
    (lo : kind.lower w ≤ n) (hi : n ≤ kind.upper w) :
    kind.value (BitVec.ofInt w n) = n := by
  cases kind with
  | unsigned =>
    simp only [lower, upper] at lo hi
    have h : n < (2 ^ w : ℤ) := by omega
    rw [value, BitVec.toNat_ofInt, Int.natCast_pow, show ((2 : ℕ) : ℤ) = 2 from rfl,
      Int.emod_eq_of_lt lo h]
    exact Int.toNat_of_nonneg lo
  | signed =>
    by_cases hw : w = 0
    · subst w
      have hn : n = 0 := by simpa [lower, upper] using le_antisymm hi lo
      simp [value, hn]
    · simp only [lower, if_neg hw, upper] at lo hi
      exact BitVec.toInt_ofInt_eq_self (Nat.pos_of_ne_zero hw) lo (by omega)

/-- The decoding of a fixed-width word determines the word in either kind. -/
theorem value_injective (kind : IntegerKind) (w : ℕ) :
    Function.Injective (kind.value (w := w)) := by
  intro a b h
  cases kind with
  | unsigned => exact BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp h)
  | signed => exact BitVec.eq_of_toInt_eq h

end IntegerKind

namespace Spec
open Interchange
noncomputable section

/-- A conversion result fixes the decoded integer and all five local flags. -/
def ToIntegerResult (kind : IntegerKind) {w : ℕ} (n : ℤ) (raises : Exception → Prop)
    (r : Result (BitVec w)) : Prop :=
  kind.value r.value = n ∧ ∀ e, r.flags e = true ↔ raises e

/-- Range is tested on the mathematically rounded integer. Invalid takes
priority over inexact, including when a fractional input clamps. -/
def FiniteToInteger (kind : IntegerKind) {w : ℕ} (reportInexact : Bool) (mode : RoundingMode)
    (x : ℝ) (r : Result (BitVec w)) : Prop :=
  let n := roundInteger mode x
  let lo := kind.lower w
  let hi := kind.upper w
  ToIntegerResult kind (min hi (max lo n))
    (fun e => match e with
      | .invalid => n < lo ∨ hi < n
      | .inexact => lo ≤ n ∧ n ≤ hi ∧ reportInexact = true ∧ (n : ℝ) ≠ x
      | _ => False) r

/-- Infinities clamp by sign. Both kinds of NaN return zero. Each of these
nonfinite conversions signals invalid as its sole local exception. -/
def ToInteger (I : Interchange) (kind : IntegerKind) {w : ℕ} (reportInexact : Bool)
    (mode : RoundingMode) (a : I.Word) (r : Result (BitVec w)) : Prop :=
  match Datum.decode I a with
  | .infinity negative =>
    ToIntegerResult kind (if negative then kind.lower w else kind.upper w) (· = .invalid) r
  | .quietNaN .. | .signalingNaN .. => ToIntegerResult kind 0 (· = .invalid) r
  | _ => FiniteToInteger kind reportInexact mode (I.value a) r

private theorem ToIntegerResult.unique {kind : IntegerKind} {w : ℕ} {n : ℤ}
    {raises : Exception → Prop} {r s : Result (BitVec w)}
    (hr : ToIntegerResult kind n raises r) (hs : ToIntegerResult kind n raises s) : r = s := by
  have hv := kind.value_injective w (hr.1.trans hs.1.symm)
  have hf : r.flags = s.flags := by
    funext e
    exact Bool.eq_iff_iff.mpr ((hr.2 e).trans (hs.2 e).symm)
  cases r
  cases s
  congr

/-- Agreement with the contract determines the exact word and all flags. -/
theorem ToInteger.unique {I : Interchange} {kind : IntegerKind} {w : ℕ}
    {reportInexact : Bool} {mode : RoundingMode} {a : I.Word} {r s : Result (BitVec w)}
    (hr : ToInteger I kind reportInexact mode a r)
    (hs : ToInteger I kind reportInexact mode a s) : r = s := by
  cases hd : Datum.decode I a <;>
    simp only [ToInteger, hd, FiniteToInteger] at hr hs <;>
    exact hr.unique hs

/-- Invalid suppresses inexact in both reporting profiles. -/
theorem ToInteger.invalid_excludes_inexact {I : Interchange} {kind : IntegerKind} {w : ℕ}
    {reportInexact : Bool} {mode : RoundingMode} {a : I.Word} {r : Result (BitVec w)}
    (hr : ToInteger I kind reportInexact mode a r) (hinvalid : r.flags .invalid = true) :
    r.flags .inexact = false := by
  apply Bool.eq_false_iff.mpr
  intro hinexact
  cases hd : Datum.decode I a <;> simp only [ToInteger, hd, FiniteToInteger] at hr
  all_goals
    have hi := (hr.2 .invalid).mp hinvalid
    have hx := (hr.2 .inexact).mp hinexact
    first | exact Exception.noConfusion hx | omega

/-- Any finite input rounding to zero converts validly to unsigned, including
negative inputs. Exact reporting signals inexact precisely for nonzero inputs. -/
theorem ToInteger.unsigned_roundsToZero {I : Interchange} {w : ℕ}
    {reportInexact : Bool} {mode : RoundingMode} {a : I.Word} {r : Result (BitVec w)}
    (hr : ToInteger I .unsigned reportInexact mode a r)
    (hf : (Datum.decode I a).isFinite = true) (hn : roundInteger mode (I.value a) = 0) :
    r.value = 0 ∧ ∀ e, r.flags e = true ↔
      e = .inexact ∧ reportInexact = true ∧ I.value a ≠ 0 := by
  have hfin : FiniteToInteger .unsigned reportInexact mode (I.value a) r := by
    cases hd : Datum.decode I a <;> simp_all only [ToInteger, Datum.isFinite, Bool.false_eq_true]
  have hupper : 0 ≤ IntegerKind.unsigned.upper w := by
    simpa [IntegerKind.value] using (IntegerKind.unsigned.bounds (0 : BitVec w)).2
  simp only [FiniteToInteger, hn, IntegerKind.lower, max_self, min_eq_right hupper,
    Int.cast_zero] at hfin
  refine ⟨IntegerKind.unsigned.value_injective w (by simpa [IntegerKind.value] using hfin.1),
    fun e => (hfin.2 e).trans ?_⟩
  cases e <;> simp [not_lt.mpr hupper, hupper, ne_comm]

end
end Spec
end FP.IEEE
