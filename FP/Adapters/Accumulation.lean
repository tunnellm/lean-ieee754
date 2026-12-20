import NumericalAdapters.BinaryParameters
import FP.Basic

/-! Accumulation bounds preserve the declared number of rounding sites and
require an explicit size condition. A model's nonnegative budget alone gives no cap. -/
noncomputable section
namespace FP.Adapters

theorem gamma_denominator_pos {u : ℝ} {n : ℕ} (h : (n : ℝ) * u < 1) :
    0 < 1 - (n : ℝ) * u := by linarith

theorem gamma_nonneg {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : (n : ℝ) * u < 1) :
    0 ≤ FP.gamma u n :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg n) hu) (gamma_denominator_pos hn).le

theorem gamma_le_of_size_cap {u c : ℝ} (hu : 0 ≤ u) {n : ℕ}
    (hsize : (n : ℝ) * u ≤ c) (hc : c < 1) :
    FP.gamma u n ≤ c / (1 - c) := by
  have hn : (n : ℝ) * u < 1 := hsize.trans_lt hc
  have hn0 : 0 ≤ (n : ℝ) * u := mul_nonneg (Nat.cast_nonneg n) hu
  have hc0 : 0 ≤ c := hn0.trans hsize
  unfold FP.gamma
  rw [div_le_div_iff₀ (gamma_denominator_pos hn) (by linarith : 0 < 1 - c)]
  nlinarith

theorem growth_le_of_size_cap {u c : ℝ} (hu : 0 ≤ u) {n : ℕ}
    (hsize : (n : ℝ) * u ≤ c) (hc : c < 1) :
    FP.growth u n ≤ c / (1 - c) :=
  (FP.growth_le_gamma hu n (hsize.trans_lt hc)).trans (gamma_le_of_size_cap hu hsize hc)

theorem gamma_le_twice_size {u : ℝ} (hu : 0 ≤ u) {n : ℕ}
    (hsize : (n : ℝ) * u ≤ 1 / 2) : FP.gamma u n ≤ 2 * (n : ℝ) * u := by
  have hn : (n : ℝ) * u < 1 := by linarith
  have hn0 : 0 ≤ (n : ℝ) * u := mul_nonneg (Nat.cast_nonneg n) hu
  unfold FP.gamma
  rw [div_le_iff₀ (gamma_denominator_pos hn)]
  nlinarith

end FP.Adapters
