import FP.Adapters.Addition
namespace FP.Adapters.AdditionTests
open NumericalAdapters

/-- A small lattice example exercises the exact branch without any normal-site premise. -/
theorem tiny_grid_only :
    RelativeProfile Addition.exact (fun i => i.1 + i.2)
      (fun i => i.1 = 1 ∧ i.2 = 1) (fun _ => 0) := by
  apply Addition.relative_profile (S := fun z => z = 0 ∨ z = 1 ∨ z = 2)
    (add := fun x y => x + y) (guard := fun x y => x = 1 ∧ y = 1) 3 0
    (by norm_num)
  · intro x y hg
    rcases hg with ⟨rfl, rfl⟩
    constructor
    · norm_num
    · intro z _
      simp only [sub_self, abs_zero]
      exact abs_nonneg _
  · intro x y hg _
    rcases hg with ⟨rfl, rfl⟩
    norm_num
  · intro x y hg hn
    rcases hg with ⟨rfl, rfl⟩
    norm_num at hn

theorem tiny_execution :
    ∃ y, (some ((1 : ℝ) + 1) : Option ℝ) = some y ∧
      FP.RelativeError 0 (1 + 1) y := by
  exact Addition.execution_relative
    (show OperationRealizesOn (fun i : ℝ × ℝ => i.1 + i.2) some
      (fun i => i.1 + i.2) (fun i => i.1 = 1 ∧ i.2 = 1) from ⟨fun _ _ => rfl⟩)
    tiny_grid_only (i := (1, 1)) ⟨rfl, rfl⟩

end FP.Adapters.AdditionTests
