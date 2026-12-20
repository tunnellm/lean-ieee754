import NumericalAdapters.Error.Basic

/-! Compatibility names for the backend-neutral numerical-analysis API. -/
noncomputable section
namespace FP

def RelativeError (u x y : ℝ) : Prop :=
  ∃ δ : ℝ, |δ| ≤ u ∧ y = x * (1 + δ)
theorem relativeError_of_abs {u x y : ℝ} (hu : 0 ≤ u)
    (h : |y - x| ≤ u * |x|) : RelativeError u x y := NumericalAdapters.Error.relativeError_of_abs hu h

def growth (u : ℝ) (n : ℕ) : ℝ := (1 + u) ^ n - 1
def gamma (u : ℝ) (n : ℕ) : ℝ := (n * u) / (1 - n * u)
theorem growth_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) : 0 ≤ growth u n := NumericalAdapters.Error.growth_nonneg hu n

theorem growth_mono {u : ℝ} (hu : 0 ≤ u) {m n : ℕ} (h : m ≤ n) :
    growth u m ≤ growth u n := NumericalAdapters.Error.growth_mono hu h

theorem factor_bound {u a b : ℝ} {m n : ℕ} (hu : 0 ≤ u)
    (ha : |a - 1| ≤ growth u m) (hb : |b - 1| ≤ growth u n) :
    |a * b - 1| ≤ growth u (m + n) := NumericalAdapters.Error.factor_bound hu ha hb

theorem one_add_error {u δ : ℝ} (h : |δ| ≤ u) :
    |(1 + δ) - 1| ≤ growth u 1 := NumericalAdapters.Error.one_add_error h

theorem growth_le_gamma {u : ℝ} (hu : 0 ≤ u) (n : ℕ) (hn : n * u < 1) :
    growth u n ≤ gamma u n := NumericalAdapters.Error.growth_le_gamma hu n hn


end FP
