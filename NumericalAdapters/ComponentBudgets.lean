import NumericalAdapters.Operation
import NumericalAdapters.Representation
import NumericalAdapters.Error.Mixed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From local budgets to residuals and norms, using Mathlib's existing finite
function/Lp norms. These rules do not manufacture input perturbations for an
arbitrary problem or a common matrix perturbation from independent dot witnesses. -/
noncomputable section
namespace NumericalAdapters.ComponentBudgets
open scoped BigOperators

theorem residual_witness {ι E : Type*} [NormedAddCommGroup E]
    (computed exact : ι → E) (budget : ι → ℝ)
    (h : ∀ i, ‖computed i - exact i‖ ≤ budget i) :
    ∃ residual : ι → E,
      (∀ i, computed i = exact i + residual i) ∧
      (∀ i, ‖residual i‖ ≤ budget i) := by
  refine ⟨fun i => computed i - exact i, ?_, h⟩
  intro i
  simp

/-- Retain each site's relative budget and underflow allowance. -/
theorem of_mixed {ι : Type*} (computed exact u eta : ι → ℝ)
    (h : ∀ i, Error.MixedError (u i) (eta i) (exact i) (computed i)) :
    ∀ i, |computed i - exact i| ≤ u i * |exact i| + eta i := h

theorem decoded_components {ι α : Type*} {execute : ι → α}
    {decode : α → Option ℝ} {model exact budget : ι → ℝ} {guard : ι → Prop}
    (hr : OperationRealizesOn execute decode model guard)
    (he : OperationErrorOn exact model guard (fun i x y => |y - x| ≤ budget i))
    (hg : ∀ i, guard i) :
    ∃ actual : ι → ℝ, FunctionRep decode execute actual ∧
      ∀ i, |actual i - exact i| ≤ budget i :=
  ⟨model, fun i => hr.value i (hg i), fun i => he.bound i (hg i)⟩

theorem norm_inf {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (residual : ι → E) {radius : ℝ} (hr : 0 ≤ radius)
    (h : ∀ i, ‖residual i‖ ≤ radius) : ‖residual‖ ≤ radius :=
  (pi_norm_le_iff_of_nonneg hr).mpr h

theorem norm_one {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (residual : ι → E) (budget : ι → ℝ)
    (h : ∀ i, ‖residual i‖ ≤ budget i) :
    ‖WithLp.toLp 1 residual‖ ≤ ∑ i, budget i := by
  rw [PiLp.norm_eq_of_L1]
  exact Finset.sum_le_sum (fun i _ => h i)

theorem norm_two {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (residual : ι → E) (budget : ι → ℝ)
    (h : ∀ i, ‖residual i‖ ≤ budget i) :
    ‖WithLp.toLp 2 residual‖ ≤ Real.sqrt (∑ i, budget i ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum (fun i _ =>
    (sq_le_sq₀ (norm_nonneg (residual i)) ((norm_nonneg _).trans (h i))).mpr (h i))

theorem norm_two_uniform {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (residual : ι → E) {radius : ℝ} (hr : 0 ≤ radius)
    (h : ∀ i, ‖residual i‖ ≤ radius) :
    ‖WithLp.toLp 2 residual‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * radius := by
  have hb := norm_two residual (fun _ => radius) h
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hr] using hb

/-- In curried matrices the Pi norm is the entrywise maximum, not the
operator infinity norm (which is a maximum of row sums). -/
theorem matrix_entry_max {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup E] (residual : ι → κ → E) {radius : ℝ}
    (hr : 0 ≤ radius) (h : ∀ i j, ‖residual i j‖ ≤ radius) :
    ‖residual‖ ≤ radius :=
  norm_inf residual hr (fun i => norm_inf (residual i) hr (h i))

theorem row_budget {ι κ E : Type*} [Fintype κ] [SeminormedAddCommGroup E]
    (residual : ι → κ → E) (budget : ι → κ → ℝ)
    (h : ∀ i j, ‖residual i j‖ ≤ budget i j) :
    ∀ i, ∑ j, ‖residual i j‖ ≤ ∑ j, budget i j :=
  fun i => Finset.sum_le_sum (fun j _ => h i j)

theorem matrix_two_budget {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup E] (residual : ι → κ → E) (budget : ι → κ → ℝ)
    (h : ∀ i j, ‖residual i j‖ ≤ budget i j) :
    ‖WithLp.toLp 2 (fun p : ι × κ => residual p.1 p.2)‖ ≤
      Real.sqrt (∑ i, ∑ j, budget i j ^ 2) := by
  simpa only [Fintype.sum_prod_type] using
    norm_two (fun p : ι × κ => residual p.1 p.2)
      (fun p => budget p.1 p.2) (fun p => h p.1 p.2)

theorem matrix_two_uniform {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup E] (residual : ι → κ → E) {radius : ℝ}
    (hr : 0 ≤ radius) (h : ∀ i j, ‖residual i j‖ ≤ radius) :
    ‖WithLp.toLp 2 (fun p : ι × κ => residual p.1 p.2)‖ ≤
      Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * radius := by
  simpa only [Fintype.card_prod, Nat.cast_mul] using
    norm_two_uniform (fun p : ι × κ => residual p.1 p.2) hr (fun p => h p.1 p.2)

/-- Combine separately bounded real and imaginary components with the
Euclidean factor, rather than interpreting a real/imaginary pair's max norm
as the complex norm. -/
theorem complex_components {computed exact : ℂ} {realBudget imagBudget : ℝ}
    (hr : |computed.re - exact.re| ≤ realBudget)
    (hi : |computed.im - exact.im| ≤ imagBudget) :
    ‖computed - exact‖ ≤ Real.sqrt (realBudget ^ 2 + imagBudget ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  apply Real.sqrt_le_sqrt
  have hreal : (computed.re - exact.re) ^ 2 ≤ realBudget ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hr)).mpr hr
  have himag : (computed.im - exact.im) ^ 2 ≤ imagBudget ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hi)).mpr hi
  dsimp only [Complex.sub_re, Complex.sub_im]
  nlinarith

theorem complex_relative_bound {computed exact : ℂ} {u : ℝ} (hu : 0 ≤ u)
    (hr : |computed.re - exact.re| ≤ u * |exact.re|)
    (hi : |computed.im - exact.im| ≤ u * |exact.im|) :
    ‖computed - exact‖ ≤ u * ‖exact‖ := by
  have h := complex_components hr hi
  have he : Real.sqrt ((u * |exact.re|) ^ 2 + (u * |exact.im|) ^ 2) = u * ‖exact‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hs : (u * |exact.re|) ^ 2 + (u * |exact.im|) ^ 2 =
        u ^ 2 * (exact.re * exact.re + exact.im * exact.im) := by
      simp only [mul_pow, sq_abs]
      ring
    rw [hs, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu]
  rwa [he] at h

theorem complex_mixed_bound {computed exact : ℂ} {ur ui er ei : ℝ}
    (hr : Error.MixedError ur er exact.re computed.re)
    (hi : Error.MixedError ui ei exact.im computed.im) :
    ‖computed - exact‖ ≤
      Real.sqrt ((ur * |exact.re| + er) ^ 2 + (ui * |exact.im| + ei) ^ 2) :=
  complex_components hr hi

end NumericalAdapters.ComponentBudgets
