import FP.IEEE.Software.WordRounding

import FP.IEEE.Spec.RoundingCharacterization
import FP.IEEE.IntegerKind

/-! Width-parametric integer conversion, rounded once at the destination. -/
namespace FP.IEEE

namespace Software
open Interchange

def fromInteger (I : Interchange) [I.Valid] (m : RoundingMode) (n : ℤ) : Result I.Word :=
  roundWithMode I m n false

def fromBits (I : Interchange) [I.Valid] (m : RoundingMode) (kind : IntegerKind)
    {w : ℕ} (a : BitVec w) : Result I.Word :=
  fromInteger I m (kind.value a)

variable (I : Interchange) [I.Valid] (m : RoundingMode)

theorem fromInteger_spec (n : ℤ) : Spec.Rounding I m n false (fromInteger I m n) := by
  simpa only [fromInteger, Rat.cast_intCast] using roundWithMode_spec I m n false

theorem fromBits_iff (kind : IntegerKind) {w : ℕ} (a : BitVec w) (r : Result I.Word) :
    Spec.Rounding I m (kind.value a) false r ↔ r = fromBits I m kind a :=
  ⟨fun h => rounding_unique h (fromInteger_spec I m _), fun h => h.symm ▸ fromInteger_spec I m _⟩

theorem fromInteger_zero :
    fromInteger I m 0 = Result.pure (Datum.zero false).encode := by
  rw [fromInteger, Int.cast_zero, exact_zero]

theorem fromInteger_exact (n : ℤ) :
    I.decode? (fromInteger I m n).value = some (n : ℝ) ↔ I.format.Representable (n : ℝ) := by
  constructor
  · intro h
    unfold Interchange.decode? at h
    split at h
    · rename_i hf
      rw [← Option.some.inj h]
      exact I.value_representable _ hf
    · contradiction
  · intro h
    simpa only [fromInteger, Rat.cast_intCast] using
      (roundWithMode_exact I m n false (by simpa only [Rat.cast_intCast] using h)).1

theorem fromInteger_clear (n : ℤ) :
    (fromInteger I m n).flags = Flags.empty ↔ I.format.Representable (n : ℝ) := by
  constructor
  · intro h
    apply (fromInteger_exact I m n).mp
    simpa only [fromInteger, Rat.cast_intCast] using roundWithMode_exact_of_no_flags I m n false h
  · intro h
    exact (roundWithMode_exact I m n false (by simpa only [Rat.cast_intCast] using h)).2

theorem fromInteger_inexact (n : ℤ) :
    (fromInteger I m n).flags .inexact = true ↔ ¬ I.format.Representable (n : ℝ) := by
  have hf := (fromInteger_spec I m n).flags
  rw [← fromInteger_clear I m n]
  constructor
  · intro h k
    rw [k] at h
    contradiction
  · contrapose!
    intro h
    have hi := mt hf.inexact.mpr h
    apply (fromInteger_clear I m n).mpr
    apply (fromInteger_exact I m n).mp
    obtain ⟨ho, he⟩ := not_or.mp hi
    rw [(fromInteger_spec I m n).finite ho, not_not.mp he]

theorem fromInteger_no_underflow (hmin : I.format.emin ≤ 0) (n : ℤ) :
    (fromInteger I m n).flags .underflow = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have ht := ((fromInteger_spec I m n).flags.underflow.mp h).2.2
  by_cases hn : n = 0
  · subst n
    simp [fromInteger_zero, Result.pure, Flags.empty] at h
  have he : 0 ≤ Int.log 2 |(n : ℝ)| := by
    apply (Int.zpow_le_iff_le_log (by norm_num) (abs_pos.mpr (by exact_mod_cast hn : (n : ℝ) ≠ 0))).mp
    rw [zpow_zero]
    exact_mod_cast (show (1 : ℤ) ≤ |n| from Int.add_one_le_of_lt (abs_pos.mpr hn))
  exact ht.2.not_ge ((zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (hmin.trans he)).trans (Spec.precisionRound_abs_lower _ m _ (by exact_mod_cast hn)))

theorem fromInteger_overflow (n : ℤ) :
    (fromInteger I m n).flags .overflow = false ↔ match m with
    | .nearestEven | .nearestAway => |(n : ℝ)| < I.format.overflowThreshold
    | .towardZero => |(n : ℝ)| < (2 : ℝ)^(I.format.emax + 1)
    | .towardNegative => -I.format.maxFinite ≤ (n : ℝ) ∧ (n : ℝ) < (2 : ℝ)^(I.format.emax + 1)
    | .towardPositive => -(2 : ℝ)^(I.format.emax + 1) < (n : ℝ) ∧ (n : ℝ) ≤ I.format.maxFinite := by
  rw [Bool.eq_false_iff, Ne, (fromInteger_spec I m n).flags.overflow]
  exact Spec.noOverflowWithMode_iff _ _ _

/-- A format contains every integer through both endpoints ±2^precision
provided the significand can be placed at exponents zero and one. -/
structure IntegerRange (F : Format) : Prop where
  low : F.emin ≤ 0
  high : (F.precision : ℤ) ≤ F.emax

theorem integerRange32 : IntegerRange binary32 := ⟨by decide, by decide⟩
theorem integerRange64 : IntegerRange binary64 := ⟨by decide, by decide⟩

theorem integer_representable {F : Format} (hr : IntegerRange F) (n : ℤ)
    (hn : |n| ≤ 2 ^ F.precision) : F.Representable (n : ℝ) := by
  have hl := hr.low
  have hh := hr.high
  unfold Format.precision at hh
  rcases hn.lt_or_eq with h | h
  · exact ⟨n, 0, by omega, by omega, by exact_mod_cast h, by simp⟩
  have hm : |((2 ^ F.fractionBits : ℤ) : ℝ)| < (2 : ℝ)^F.precision := by
    simp [Format.precision, pow_succ]
  have e : n = 2 ^ F.precision ∨ n = -(2 ^ F.precision) := by
    rcases le_total 0 n with h0 | h0
    · exact Or.inl ((abs_of_nonneg h0).symm.trans h)
    · rw [abs_of_nonpos h0] at h
      exact Or.inr (by omega)
  rcases e with rfl | rfl
  · exact ⟨2 ^ F.fractionBits, 1, by omega, by omega, hm, by simp [Format.precision, pow_succ]⟩
  · exact ⟨-(2 ^ F.fractionBits), 1, by omega, by omega, by simpa using hm,
      by simp [Format.precision, pow_succ]⟩

theorem fromBits_exact (hr : IntegerRange I.format) {w : ℕ} (k : IntegerKind) (a : BitVec w)
    (hw : w ≤ I.format.precision + (if k = .signed then 1 else 0)) :
    I.decode? (fromBits I m k a).value = some (k.value a : ℝ) ∧
      (fromBits I m k a).flags = Flags.empty := by
  have hn : |k.value a| ≤ 2 ^ I.format.precision := by
    obtain ⟨lo,hi⟩ := k.bounds a
    rw [abs_le]
    cases k <;> simp [IntegerKind.upper, IntegerKind.lower] at hw lo hi
    · have := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hw
      omega
    · have := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2)
        (show w - 1 ≤ I.format.precision by omega)
      omega
  have hp := integer_representable hr _ hn
  exact ⟨(fromInteger_exact I m _).mpr hp, (fromInteger_clear I m _).mpr hp⟩

end Software
end FP.IEEE
