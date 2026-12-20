import NumericalAdapters.Error.Mixed
import FP.Basic

/-! Compatibility names for the backend-neutral numerical-analysis API. -/
noncomputable section
namespace FP
open scoped BigOperators

def MixedError (u ε z zhat : ℝ) : Prop := |zhat - z| ≤ u * |z| + ε
theorem mixedError_decomposition {u ε z zhat : ℝ} (hu : 0 ≤ u) (hε : 0 ≤ ε) :
    MixedError u ε z zhat ↔
      ∃ δ ρ : ℝ, |δ| ≤ u ∧ |ρ| ≤ ε ∧ zhat = z * (1 + δ) + ρ := NumericalAdapters.Error.mixedError_decomposition hu hε

theorem mixedError_zero_iff {u z zhat : ℝ} (hu : 0 ≤ u) :
    MixedError u 0 z zhat ↔ RelativeError u z zhat := NumericalAdapters.Error.mixedError_zero_iff hu

theorem MixedError.add {u ε a b a' b' c Ea Eb : ℝ} (hu : 0 ≤ u)
    (ha : |a' - a| ≤ Ea) (hb : |b' - b| ≤ Eb)
    (hc : MixedError u ε (a' + b') c) :
    |c - (a + b)| ≤ (1 + u) * (Ea + Eb) + u * |a + b| + ε := NumericalAdapters.Error.MixedError.add hu ha hb hc

theorem product_input_error {a b a' b' Ea Eb : ℝ}
    (ha : |a' - a| ≤ Ea) (hb : |b' - b| ≤ Eb) :
    |a' * b' - a * b| ≤ |a| * Eb + |b| * Ea + Ea * Eb := NumericalAdapters.Error.product_input_error ha hb

theorem MixedError.mul {u ε a b a' b' c Ea Eb : ℝ} (hu : 0 ≤ u)
    (ha : |a' - a| ≤ Ea) (hb : |b' - b| ≤ Eb)
    (hc : MixedError u ε (a' * b') c) :
    |c - a * b| ≤ (1 + u) * (|a| * Eb + |b| * Ea + Ea * Eb) + u * |a * b| + ε := NumericalAdapters.Error.MixedError.mul hu ha hb hc

def geomWeight (u : ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, (1 + u) ^ j
@[simp] theorem geomWeight_zero (u : ℝ) : geomWeight u 0 = 0 := NumericalAdapters.Error.geomWeight_zero u

theorem geomWeight_succ (u : ℝ) (n : ℕ) :
    geomWeight u (n + 1) = 1 + (1 + u) * geomWeight u n := NumericalAdapters.Error.geomWeight_succ u n

theorem geomWeight_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) : 0 ≤ geomWeight u n := NumericalAdapters.Error.geomWeight_nonneg hu n

theorem recurrence_bound {u : ℝ} (hu : 0 ≤ u) (E d : ℕ → ℝ)
    (hstep : ∀ k, E (k + 1) ≤ (1 + u) * E k + d k) (n : ℕ) :
    E n ≤ (1 + u) ^ n * E 0 + ∑ i ∈ Finset.range n, (1 + u) ^ (n - 1 - i) * d i := NumericalAdapters.Error.recurrence_bound hu E d hstep n

@[simp] theorem geomWeight_zero_u (n : ℕ) : geomWeight 0 n = n := NumericalAdapters.Error.geomWeight_zero_u n


end FP
