import FP.MixedError
import NumericalAdapters.Budgets
import Mathlib.Tactic.NormNum

set_option backward.isDefEq.respectTransparency false
namespace FP.Adapters.BudgetTests
open NumericalAdapters
open scoped BigOperators

/-- The curried Pi norm is a maximum entry; a row one-norm still pays for
both columns. Treating either as the other would lose a dimension factor. -/
theorem entry_max_and_row_one :
    ‖(fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ))‖ = 1 ∧
      ‖WithLp.toLp 1 (fun _ : Fin 2 => (1 : ℝ))‖ = 2 := by
  norm_num [PiLp.norm_eq_of_L1]

/-- Bounding both components by one does not bound a complex norm by one. -/
theorem complex_requires_euclidean_factor : 1 < ‖(⟨1, 1⟩ : ℂ)‖ := by
  have hs := Complex.sq_norm (⟨1, 1⟩ : ℂ)
  norm_num [Complex.normSq_apply] at hs
  nlinarith [norm_nonneg (⟨1, 1⟩ : ℂ)]

theorem empty_two_norm :
    ‖WithLp.toLp 2 (fun i : Fin 0 => (i.elim0 : ℝ))‖ = 0 := by
  simp [PiLp.norm_eq_of_L2]

/-- An additive floor at a zero exact value cannot become a multiplicative
complex witness, even though both component mixed contracts hold. -/
theorem complex_zero_floor :
    FP.MixedError 0 ((1 : ℝ) / 8) 0 ((1 : ℝ) / 8) ∧
      ¬∃ d : ℂ, (⟨(1 : ℝ) / 8, (1 : ℝ) / 8⟩ : ℂ) = 0 * (1 + d) := by
  norm_num [FP.MixedError, Complex.ext_iff]

end FP.Adapters.BudgetTests
