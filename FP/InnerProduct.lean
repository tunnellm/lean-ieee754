import NumericalAdapters.DotAnalysis
import FP.Basic

/-! Compatibility statements for the canonical neutral dot analysis. -/
noncomputable section
namespace FP
open scoped BigOperators

def roundedDot (r : ℝ → ℝ) (x y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => r (roundedDot r x y n + r (x n * y n))

def SafeTrace (P : ℝ → Prop) (r : ℝ → ℝ) (x y : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ i < n, P (x i * y i) ∧ P (roundedDot r x y i + r (x i * y i))

def BackwardStable (ε : ℝ) (x y : ℕ → ℝ) (n : ℕ) (s : ℝ) : Prop :=
  ∃ x' : ℕ → ℝ, s = ∑ i ∈ Finset.range n, x' i * y i ∧
    ∀ i < n, |x' i - x i| ≤ ε * |x i|

theorem roundedDot_eq (r : ℝ → ℝ) (x y : ℕ → ℝ) (n : ℕ) :
    roundedDot r x y n = NumericalAdapters.DotAnalysis.roundedDot r x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change r (roundedDot r x y n+r (x n*y n)) =
      r (NumericalAdapters.DotAnalysis.roundedDot r x y n+r (x n*y n))
    rw [ih]

theorem roundedDot_weights : ∀ (u : ℝ) (hu : 0 ≤ u) (r : ℝ → ℝ)
    (P : ℝ → Prop) (hr : ∀ z, P z → RelativeError u z (r z))
    (x y : ℕ → ℝ) (n : ℕ) (hs : SafeTrace P r x y n),
    ∃ w : ℕ → ℝ,
      roundedDot r x y n = ∑ i ∈ Finset.range n, x i * y i * w i ∧
      ∀ i < n, |w i - 1| ≤ growth u (2 * n) :=
  by simpa only [SafeTrace,NumericalAdapters.DotAnalysis.SafeTrace,roundedDot_eq, RelativeError,NumericalAdapters.Error.RelativeError, BackwardStable,NumericalAdapters.DotAnalysis.BackwardStable, growth,NumericalAdapters.Error.growth] using
    @NumericalAdapters.DotAnalysis.roundedDot_weights

theorem roundedDot_backward : ∀ (u : ℝ) (hu : 0 ≤ u) (r : ℝ → ℝ)
    (P : ℝ → Prop) (hr : ∀ z, P z → RelativeError u z (r z))
    (x y : ℕ → ℝ) (n : ℕ) (hs : SafeTrace P r x y n),
    BackwardStable (growth u (2 * n)) x y n (roundedDot r x y n) :=
  by simpa only [SafeTrace,NumericalAdapters.DotAnalysis.SafeTrace,roundedDot_eq, RelativeError,NumericalAdapters.Error.RelativeError, BackwardStable,NumericalAdapters.DotAnalysis.BackwardStable, growth,NumericalAdapters.Error.growth] using
    @NumericalAdapters.DotAnalysis.roundedDot_backward

theorem BackwardStable.mono : ∀ {ε ε' : ℝ} {x y : ℕ → ℝ} {n : ℕ} {s : ℝ}
    (h : BackwardStable ε x y n s) (he : ε ≤ ε'),
    BackwardStable ε' x y n s :=
  @NumericalAdapters.DotAnalysis.BackwardStable.mono

theorem traditional_innerProduct_backward : ∀ (u : ℝ) (hu : 0 ≤ u)
    (r : ℝ → ℝ) (hr : ∀ z, RelativeError u z (r z))
    (x y : ℕ → ℝ) (n : ℕ) (hn : (2 * n : ℕ) * u < 1),
    BackwardStable (gamma u (2 * n)) x y n (roundedDot r x y n) :=
  by simpa only [roundedDot_eq,RelativeError,NumericalAdapters.Error.RelativeError, BackwardStable,NumericalAdapters.DotAnalysis.BackwardStable,gamma,NumericalAdapters.Error.gamma] using @NumericalAdapters.DotAnalysis.traditional_innerProduct_backward

end FP
