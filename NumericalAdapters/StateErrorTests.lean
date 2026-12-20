import NumericalAdapters.StateError

noncomputable section
namespace NumericalAdapters.StateErrorTests
open Error
open scoped BigOperators

theorem mixed_affine_step {g b computed ideal next u eta : ℝ} (hg : 0 ≤ g)
    (he : MixedError u eta (g*computed+b) next) :
    |next-(g*ideal+b)| ≤ g*|computed-ideal|+(u*|g*computed+b|+eta) := by
  have localResidual : ‖next-(g*computed+b)‖ ≤ u*|g*computed+b|+eta := by
    simpa [MixedError] using he
  have localGain : ‖(g*computed+b)-(g*ideal+b)‖ ≤ g*‖computed-ideal‖ := by
    rw [show (g*computed+b)-(g*ideal+b) = g*(computed-ideal) by ring]
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hg,le_refl]
  simpa using StateError.local_step (fun x => g*x+b) computed ideal next localResidual localGain

/-- Every local u/eta is retained, and gains may vary between iterations. -/
theorem mixed_product_sum (exact computed gain offset u eta : ℕ → ℝ)
    (initial : ℝ) (n : ℕ) (hi : |computed 0-exact 0| ≤ initial)
    (hg : ∀ k, k < n → 0 ≤ gain k)
    (reference : ∀ k, k < n → exact (k+1) = gain k*exact k+offset k)
    (rounding : ∀ k, k < n →
      MixedError (u k) (eta k) (gain k*computed k+offset k) (computed (k+1))) :
    |computed n-exact n| ≤ initial*(∏ k ∈ Finset.range n, gain k) +
      ∑ k ∈ Finset.range n, (u k*|gain k*computed k+offset k|+eta k)*
        (∏ j ∈ Finset.Ico (k+1) n, gain j) := by
  apply StateError.product_sum_bound (fun k => |computed k-exact k|) gain
    (fun k => u k*|gain k*computed k+offset k|+eta k) initial n hi hg
  intro k hk
  rw [reference k hk]
  exact mixed_affine_step (hg k hk) (rounding k hk)

/-- The sum specialization requires an independently justified gain cap. -/
theorem nonexpansive_mixed (exact computed gain offset u eta : ℕ → ℝ)
    (initial : ℝ) (n : ℕ) (hi : |computed 0-exact 0| ≤ initial)
    (hg : ∀ k, k < n → 0 ≤ gain k ∧ gain k ≤ 1)
    (hu : ∀ k, k < n → 0 ≤ u k) (heta : ∀ k, k < n → 0 ≤ eta k)
    (reference : ∀ k, k < n → exact (k+1) = gain k*exact k+offset k)
    (rounding : ∀ k, k < n →
      MixedError (u k) (eta k) (gain k*computed k+offset k) (computed (k+1))) :
    |computed n-exact n| ≤ initial +
      ∑ k ∈ Finset.range n, (u k*|gain k*computed k+offset k|+eta k) := by
  apply StateError.nonexpansive_bound (fun k => |computed k-exact k|) gain
    (fun k => u k*|gain k*computed k+offset k|+eta k) initial n
    ((abs_nonneg _).trans hi) hi hg
  · intro k hk
    exact add_nonneg (mul_nonneg (hu k hk) (abs_nonneg _)) (heta k hk)
  · intro k hk
    rw [reference k hk]
    exact mixed_affine_step (hg k hk).1 (rounding k hk)

example (error gain residual : ℕ → ℝ) (initial : ℝ) (hi : error 0 ≤ initial) :
    error 0 ≤ initial*(∏ k ∈ Finset.range 0, gain k) +
      ∑ k ∈ Finset.range 0, residual k*(∏ j ∈ Finset.Ico (k+1) 0, gain j) := by
  simpa using hi

end NumericalAdapters.StateErrorTests

/-- info: 'NumericalAdapters.StateError.product_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.StateError.product_sum_bound

/-- info: 'NumericalAdapters.StateErrorTests.mixed_product_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.StateErrorTests.mixed_product_sum

/-- info: 'NumericalAdapters.StateErrorTests.nonexpansive_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.StateErrorTests.nonexpansive_mixed
