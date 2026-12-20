import NumericalAdapters.DotAnalysis
import FP.MixedError
import FP.InnerProduct

/-! Compatibility statements for the canonical neutral dot analysis. -/
noncomputable section
namespace FP
open scoped BigOperators

def MixedBackwardStable (β B : ℝ) (x y : ℕ → ℝ) (n : ℕ) (s : ℝ) : Prop :=
  ∃ x' : ℕ → ℝ, ∃ ρ : ℝ, s = (∑ i ∈ Finset.range n, x' i * y i) + ρ ∧
    (∀ i < n, |x' i - x i| ≤ β * |x i|) ∧ |ρ| ≤ B

theorem mixedBackwardStable_zero_iff : ∀ (β : ℝ) (x y : ℕ → ℝ) (n : ℕ) (s : ℝ),
    MixedBackwardStable β 0 x y n s ↔ BackwardStable β x y n s :=
  @NumericalAdapters.DotAnalysis.mixedBackwardStable_zero_iff

def dotMass (x y : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, |x i * y i|

theorem dotMass_nonneg : ∀ (x y : ℕ → ℝ) (n : ℕ),
    0 ≤ dotMass x y n :=
  @NumericalAdapters.DotAnalysis.dotMass_nonneg

theorem mixedBackwardStable_of_abs : ∀ {β B : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B)
    (x y : ℕ → ℝ) (n : ℕ) (s : ℝ)
    (hs : |s - ∑ i ∈ Finset.range n, x i * y i| ≤ β * dotMass x y n + B),
    MixedBackwardStable β B x y n s :=
  @NumericalAdapters.DotAnalysis.mixedBackwardStable_of_abs

theorem MixedBackwardStable.forward : ∀ {β B : ℝ} {x y : ℕ → ℝ} {n : ℕ} {s : ℝ}
    (h : MixedBackwardStable β B x y n s),
    |s - ∑ i ∈ Finset.range n, x i * y i| ≤ β * dotMass x y n + B :=
  @NumericalAdapters.DotAnalysis.MixedBackwardStable.forward

theorem MixedBackwardStable.mono : ∀ {β B β' B' : ℝ} {x y : ℕ → ℝ} {n : ℕ} {s : ℝ}
    (h : MixedBackwardStable β B x y n s) (hβ : β ≤ β') (hB : B ≤ B'),
    MixedBackwardStable β' B' x y n s :=
  @NumericalAdapters.DotAnalysis.MixedBackwardStable.mono

def dotResidual (u ε : ℝ) (n : ℕ) : ℝ := ε * (2 + u) * geomWeight u n

theorem dotResidual_nonneg : ∀ {u ε : ℝ} (hu : 0 ≤ u) (hε : 0 ≤ ε) (n : ℕ),
    0 ≤ dotResidual u ε n :=
  @NumericalAdapters.DotAnalysis.dotResidual_nonneg

theorem roundedDot_mixed_error : ∀ {u ε : ℝ} (hu : 0 ≤ u) (_hε : 0 ≤ ε)
    (r : ℝ → ℝ) (P : ℝ → Prop) (hr : ∀ z, P z → MixedError u ε z (r z))
    (x y : ℕ → ℝ) (n : ℕ) (hs : SafeTrace P r x y n),
    |roundedDot r x y n - ∑ i ∈ Finset.range n, x i * y i| ≤
      growth u (2 * n) * dotMass x y n + dotResidual u ε n :=
  by simpa only [SafeTrace,NumericalAdapters.DotAnalysis.SafeTrace,roundedDot_eq, MixedError,NumericalAdapters.Error.MixedError, MixedBackwardStable,NumericalAdapters.DotAnalysis.MixedBackwardStable, growth,NumericalAdapters.Error.growth,dotMass,NumericalAdapters.DotAnalysis.dotMass,dotResidual,NumericalAdapters.DotAnalysis.dotResidual,geomWeight,NumericalAdapters.Error.geomWeight] using @NumericalAdapters.DotAnalysis.roundedDot_mixed_error

theorem roundedDot_mixed_backward : ∀ {u ε : ℝ} (hu : 0 ≤ u) (hε : 0 ≤ ε)
    (r : ℝ → ℝ) (P : ℝ → Prop) (hr : ∀ z, P z → MixedError u ε z (r z))
    (x y : ℕ → ℝ) (n : ℕ) (hs : SafeTrace P r x y n),
    MixedBackwardStable (growth u (2 * n)) (dotResidual u ε n) x y n (roundedDot r x y n) :=
  by simpa only [SafeTrace,NumericalAdapters.DotAnalysis.SafeTrace,roundedDot_eq, MixedError,NumericalAdapters.Error.MixedError, MixedBackwardStable,NumericalAdapters.DotAnalysis.MixedBackwardStable, growth,NumericalAdapters.Error.growth,dotMass,NumericalAdapters.DotAnalysis.dotMass,dotResidual,NumericalAdapters.DotAnalysis.dotResidual,geomWeight,NumericalAdapters.Error.geomWeight] using @NumericalAdapters.DotAnalysis.roundedDot_mixed_backward

end FP
