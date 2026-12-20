import NumericalAdapters.ComponentBudgets
import NumericalAdapters.Error.Mixed

/-! Compatibility statements using the neutral component-budget proofs. -/
noncomputable section
namespace NumericalAdapters.Budgets
open scoped BigOperators

theorem residual_witness : ∀ {ι E : Type*} [NormedAddCommGroup E]
    (computed exact : ι → E) (budget : ι → ℝ)
    (h : ∀ i, ‖computed i - exact i‖ ≤ budget i),
    ∃ residual : ι → E,
      (∀ i, computed i = exact i + residual i) ∧
      (∀ i, ‖residual i‖ ≤ budget i) :=
  @NumericalAdapters.ComponentBudgets.residual_witness

theorem of_mixed : ∀ {ι : Type*} (computed exact u eta : ι → ℝ)
    (h : ∀ i, Error.MixedError (u i) (eta i) (exact i) (computed i)),
    ∀ i, |computed i - exact i| ≤ u i * |exact i| + eta i :=
  @NumericalAdapters.ComponentBudgets.of_mixed

theorem decoded_components : ∀ {ι α : Type*} {execute : ι → α}
    {decode : α → Option ℝ} {model exact budget : ι → ℝ} {guard : ι → Prop}
    (hr : OperationRealizesOn execute decode model guard)
    (he : OperationErrorOn exact model guard (fun i x y => |y - x| ≤ budget i))
    (hg : ∀ i, guard i),
    ∃ actual : ι → ℝ, FunctionRep decode execute actual ∧
      ∀ i, |actual i - exact i| ≤ budget i :=
  @NumericalAdapters.ComponentBudgets.decoded_components

theorem norm_inf : ∀ {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (residual : ι → E) {radius : ℝ} (hr : 0 ≤ radius)
    (h : ∀ i, ‖residual i‖ ≤ radius),
    ‖residual‖ ≤ radius :=
  @NumericalAdapters.ComponentBudgets.norm_inf

theorem norm_one : ∀ {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (residual : ι → E) (budget : ι → ℝ)
    (h : ∀ i, ‖residual i‖ ≤ budget i),
    ‖WithLp.toLp 1 residual‖ ≤ ∑ i, budget i :=
  @NumericalAdapters.ComponentBudgets.norm_one

theorem norm_two : ∀ {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (residual : ι → E) (budget : ι → ℝ)
    (h : ∀ i, ‖residual i‖ ≤ budget i),
    ‖WithLp.toLp 2 residual‖ ≤ Real.sqrt (∑ i, budget i ^ 2) :=
  @NumericalAdapters.ComponentBudgets.norm_two

theorem norm_two_uniform : ∀ {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (residual : ι → E) {radius : ℝ} (hr : 0 ≤ radius)
    (h : ∀ i, ‖residual i‖ ≤ radius),
    ‖WithLp.toLp 2 residual‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * radius :=
  @NumericalAdapters.ComponentBudgets.norm_two_uniform

theorem matrix_entry_max : ∀ {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup E] (residual : ι → κ → E) {radius : ℝ}
    (hr : 0 ≤ radius) (h : ∀ i j, ‖residual i j‖ ≤ radius),
    ‖residual‖ ≤ radius :=
  @NumericalAdapters.ComponentBudgets.matrix_entry_max

theorem row_budget : ∀ {ι κ E : Type*} [Fintype κ] [SeminormedAddCommGroup E]
    (residual : ι → κ → E) (budget : ι → κ → ℝ)
    (h : ∀ i j, ‖residual i j‖ ≤ budget i j),
    ∀ i, ∑ j, ‖residual i j‖ ≤ ∑ j, budget i j :=
  @NumericalAdapters.ComponentBudgets.row_budget

theorem matrix_two_budget : ∀ {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup E] (residual : ι → κ → E) (budget : ι → κ → ℝ)
    (h : ∀ i j, ‖residual i j‖ ≤ budget i j),
    ‖WithLp.toLp 2 (fun p : ι × κ => residual p.1 p.2)‖ ≤
      Real.sqrt (∑ i, ∑ j, budget i j ^ 2) :=
  @NumericalAdapters.ComponentBudgets.matrix_two_budget

theorem matrix_two_uniform : ∀ {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup E] (residual : ι → κ → E) {radius : ℝ}
    (hr : 0 ≤ radius) (h : ∀ i j, ‖residual i j‖ ≤ radius),
    ‖WithLp.toLp 2 (fun p : ι × κ => residual p.1 p.2)‖ ≤
      Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * radius :=
  @NumericalAdapters.ComponentBudgets.matrix_two_uniform

theorem complex_components : ∀ {computed exact : ℂ} {realBudget imagBudget : ℝ}
    (hr : |computed.re - exact.re| ≤ realBudget)
    (hi : |computed.im - exact.im| ≤ imagBudget),
    ‖computed - exact‖ ≤ Real.sqrt (realBudget ^ 2 + imagBudget ^ 2) :=
  @NumericalAdapters.ComponentBudgets.complex_components

theorem complex_relative_bound : ∀ {computed exact : ℂ} {u : ℝ} (hu : 0 ≤ u)
    (hr : |computed.re - exact.re| ≤ u * |exact.re|)
    (hi : |computed.im - exact.im| ≤ u * |exact.im|),
    ‖computed - exact‖ ≤ u * ‖exact‖ :=
  @NumericalAdapters.ComponentBudgets.complex_relative_bound

theorem complex_mixed_bound : ∀ {computed exact : ℂ} {ur ui er ei : ℝ}
    (hr : Error.MixedError ur er exact.re computed.re)
    (hi : Error.MixedError ui ei exact.im computed.im),
    ‖computed - exact‖ ≤
      Real.sqrt ((ur * |exact.re| + er) ^ 2 + (ui * |exact.im| + ei) ^ 2) :=
  @NumericalAdapters.ComponentBudgets.complex_mixed_bound

end NumericalAdapters.Budgets
