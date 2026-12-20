import FP.Adapters.Correlated
namespace FP.Adapters.CorrelatedTests

theorem closed_half_grid :
    CorrelatedWitness (fun z => |z| ≤ (1 / 4 : ℝ)) (fun z => |z| ≤ (1 / 8 : ℝ))
      (1 / 8) 0 0 (-(1 / 8)) := by
  constructor
  · norm_num
  · norm_num
  · norm_num
  · exact Or.inl rfl

theorem strict_half_grid_false :
    ¬ ∃ d r, CorrelatedWitness (fun z => |z| < (1 / 2 : ℝ)) (fun z => |z| < (1 / 8 : ℝ))
      (1 / 8) 0 d r :=
  CorrelatedWitness.half_grid_strict_impossible (by norm_num) (by norm_num)

theorem enlarged_strict_half_grid :
    CorrelatedWitness (fun z => |z| < (1 / 2 : ℝ)) (fun z => |z| < (1 / 4 : ℝ))
      (1 / 8) 0 0 (-(1 / 8)) :=
  closed_half_grid.strict_both_of_slack (by norm_num) (by norm_num)

/-- A forward mixed inequality need not admit disjoint witnesses at the same budgets. -/
theorem mixed_not_correlated :
    FP.MixedError (1 / 4) (1 / 4) 1 (3 / 2) ∧
      ¬ ∃ d r, CorrelatedWitness (fun z => |z| ≤ (1 / 4 : ℝ))
        (fun z => |z| ≤ (1 / 4 : ℝ)) 1 (3 / 2) d r := by
  constructor
  · norm_num [FP.MixedError]
  · rintro ⟨d, r, h⟩
    have he := h.equation
    rcases h.disjoint with hd | hr
    · rw [hd] at he
      have hb := (abs_le.mp h.additive_bound).2
      nlinarith
    · rw [hr] at he
      have hb := (abs_le.mp h.relative_bound).2
      nlinarith

end FP.Adapters.CorrelatedTests
