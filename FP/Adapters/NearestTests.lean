import NumericalAdapters.Nearest

namespace FP.Adapters.NearestTests
open NumericalAdapters

def pairSet (y : ℝ) : Prop := y = 0 ∨ y = 2

theorem left_nearest : Nearest pairSet 1 0 := by
  constructor
  · exact Or.inl rfl
  · intro z hz
    rcases hz with rfl | rfl <;> norm_num

theorem right_nearest : Nearest pairSet 1 2 := by
  constructor
  · exact Or.inr rfl
  · intro z hz
    rcases hz with rfl | rfl <;> norm_num

/-- A nearest relation by itself cannot identify a selector at a tie. -/
theorem tie_not_unique : ∃ a b, Nearest pairSet 1 a ∧ Nearest pairSet 1 b ∧ a ≠ b :=
  ⟨0, 2, left_nearest, right_nearest, by norm_num⟩

theorem tie_not_excluded : ¬ NoNearestTie pairSet 1 := by
  intro ht
  exact ht 0 2 left_nearest right_nearest (by norm_num) (by norm_num)

/-- The policy distinguishes even and odd lower endpoints at the same midpoint. -/
theorem even_cell : CellChoice (1 / 2) (1 / 2) 0 1 True 0 := by
  norm_num [CellChoice]

theorem odd_cell : CellChoice (1 / 2) (1 / 2) 0 1 False 1 := by
  norm_num [CellChoice]

theorem wrong_even_cell : ¬ CellChoice (1 / 2) (1 / 2) 0 1 True 1 := by
  norm_num [CellChoice]

end FP.Adapters.NearestTests
