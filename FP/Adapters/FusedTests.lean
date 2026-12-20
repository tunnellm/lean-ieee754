import FP.Adapters.Fused

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FP.Adapters.FusedTests
open NumericalAdapters Fused

def grid (x : ℝ) : Prop := x = 0 ∨ x = 1 ∨ x = 2
def round (x : ℝ) : ℝ := if x ≤ 1 / 2 then 0 else if x < 3 / 2 then 1 else 2

/-- Even tie choices on these cells still distinguish fused from separate
rounding. This finite example is a contract regression, not an IEEE backend. -/
theorem fused_and_separate_differ :
    Nearest grid (1 / 2 : ℝ) (round (1 / 2)) ∧
    Nearest grid (3 / 2 : ℝ) (round (3 / 2)) ∧
    Nearest grid 1 (round 1) ∧
    round ((3 / 2 : ℝ) * 1 - 1) ≠ round (round ((3 / 2 : ℝ) * 1) - 1) := by
  have hn : ∀ x ∈ ([1 / 2, 3 / 2, 1] : List ℝ), Nearest grid x (round x) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals
      constructor
      · norm_num [grid, round]
      · intro z hz
        rcases hz with rfl | rfl | rfl <;> norm_num [round]
  refine ⟨hn _ (by simp), hn _ (by simp), hn _ (by simp), ?_⟩
  norm_num [round]

theorem residual_underflow_can_leave_defect :
    FP.MixedError 0 (1 / 8 : ℝ) (1 / 8) 0 ∧
      (0 : ℝ) + 0 ≠ (1 / 8 : ℝ) * 1 := by
  norm_num [FP.MixedError]

theorem counted_empty (fma : ℝ → ℝ → ℝ → ℝ) :
    countedDot fma (0, 0) [] = (0, 0) := rfl

end FP.Adapters.FusedTests
