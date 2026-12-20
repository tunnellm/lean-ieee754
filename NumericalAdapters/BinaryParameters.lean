import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Shared binary-format coordinates, with Higham exponents shifted by one.
This is parameter transport only, with no rounding selector or flag semantics. -/
noncomputable section
namespace NumericalAdapters

structure BinaryParameters where
  precision : ℕ
  emin : ℤ
  emax : ℤ
  precision_pos : 0 < precision
  exponent_order : emin ≤ emax

namespace BinaryParameters
def radix (_ : BinaryParameters) : ℕ := 2
def highamEmin (p : BinaryParameters) : ℤ := p.emin + 1
def highamEmax (p : BinaryParameters) : ℤ := p.emax + 1
def unitRoundoff (p : BinaryParameters) : ℝ := (2 : ℝ) ^ (-(p.precision : ℤ))
def minNormal (p : BinaryParameters) : ℝ := (2 : ℝ) ^ p.emin
def minSubnormal (p : BinaryParameters) : ℝ :=
  (2 : ℝ) ^ (p.emin + 1 - (p.precision : ℤ))
def maxFinite (p : BinaryParameters) : ℝ :=
  ((2 : ℝ) ^ p.precision - 1) * (2 : ℝ) ^ (p.emax + 1 - (p.precision : ℤ))
def overflowThreshold (p : BinaryParameters) : ℝ :=
  ((2 : ℝ) ^ p.precision - 1 / 2) * (2 : ℝ) ^ (p.emax + 1 - (p.precision : ℤ))

theorem higham_unitRoundoff (p : BinaryParameters) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (1 - (p.precision : ℤ)) = p.unitRoundoff := by
  unfold unitRoundoff
  rw [show (1 : ℤ) - (p.precision : ℤ) = 1 + -(p.precision : ℤ) by omega,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

theorem higham_minNormal (p : BinaryParameters) :
    (2 : ℝ) ^ (p.highamEmin - 1) = p.minNormal := by
  simp only [highamEmin, minNormal, add_sub_cancel_right]

theorem higham_minSubnormal (p : BinaryParameters) :
    (2 : ℝ) ^ (p.highamEmin - (p.precision : ℤ)) = p.minSubnormal := rfl

theorem higham_maxFinite (p : BinaryParameters) :
    (2 : ℝ) ^ p.highamEmax * (1 - (2 : ℝ) ^ (-(p.precision : ℤ))) =
      p.maxFinite := by
  unfold highamEmax maxFinite
  have he : p.emax + 1 = (p.precision : ℤ) + (p.emax + 1 - (p.precision : ℤ)) := by omega
  rw [he, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_neg, zpow_natCast]
  have hp : (2 : ℝ) ^ p.precision ≠ 0 := by positivity
  field_simp
  ring

theorem maxFinite_lt_overflowThreshold (p : BinaryParameters) :
    p.maxFinite < p.overflowThreshold := by
  unfold maxFinite overflowThreshold
  have hs : 0 < (2 : ℝ) ^ (p.emax + 1 - (p.precision : ℤ)) := by positivity
  nlinarith

def binary32 : BinaryParameters := ⟨24, -126, 127, by decide, by decide⟩
def binary64 : BinaryParameters := ⟨53, -1022, 1023, by decide, by decide⟩

theorem binary32_coordinates :
    binary32.radix = 2 ∧ binary32.precision = 24 ∧
      binary32.highamEmin = -125 ∧ binary32.highamEmax = 128 := by decide
theorem binary64_coordinates :
    binary64.radix = 2 ∧ binary64.precision = 53 ∧
      binary64.highamEmin = -1021 ∧ binary64.highamEmax = 1024 := by decide

theorem binary32_constants :
    binary32.unitRoundoff = (2 : ℝ) ^ (-24 : ℤ) ∧
    binary32.minNormal = (2 : ℝ) ^ (-126 : ℤ) ∧
    binary32.minSubnormal = (2 : ℝ) ^ (-149 : ℤ) ∧
    binary32.maxFinite = ((2 : ℝ) ^ (24 : ℕ) - 1) * (2 : ℝ) ^ (104 : ℤ) ∧
    binary32.overflowThreshold = ((2 : ℝ) ^ (24 : ℕ) - 1 / 2) * (2 : ℝ) ^ (104 : ℤ) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem binary64_constants :
    binary64.unitRoundoff = (2 : ℝ) ^ (-53 : ℤ) ∧
    binary64.minNormal = (2 : ℝ) ^ (-1022 : ℤ) ∧
    binary64.minSubnormal = (2 : ℝ) ^ (-1074 : ℤ) ∧
    binary64.maxFinite = ((2 : ℝ) ^ (53 : ℕ) - 1) * (2 : ℝ) ^ (971 : ℤ) ∧
    binary64.overflowThreshold = ((2 : ℝ) ^ (53 : ℕ) - 1 / 2) * (2 : ℝ) ^ (971 : ℤ) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end BinaryParameters
end NumericalAdapters

namespace NumericalAdapters.BinaryParameters

theorem unitRoundoff_pos (p : BinaryParameters) : 0 < p.unitRoundoff := by
  unfold unitRoundoff
  positivity

theorem unitRoundoff_le_of_precision (p : BinaryParameters) {k : ℕ}
    (hk : k ≤ p.precision) : p.unitRoundoff ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
  have hk' : (k : ℤ) ≤ (p.precision : ℤ) := by exact_mod_cast hk
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem unitRoundoff_le_half (p : BinaryParameters) : p.unitRoundoff ≤ 1 / 2 := by
  have h := p.unitRoundoff_le_of_precision (k := 1) p.precision_pos
  norm_num at h ⊢
  exact h

theorem count_valid_iff (p : BinaryParameters) (n : ℕ) :
    (n : ℝ) * p.unitRoundoff < 1 ↔ n < 2 ^ p.precision := by
  unfold unitRoundoff
  rw [zpow_neg, zpow_natCast, mul_inv_lt_iff₀ (by positivity), one_mul]
  norm_cast

end NumericalAdapters.BinaryParameters
