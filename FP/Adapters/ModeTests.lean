import NumericalAdapters.Modes
namespace FP.Adapters.ModeTests
open NumericalAdapters
noncomputable def unitCell : FourMode → Unit → ℝ
  | .towardPositive, _ => 1
  | _, _ => 0

theorem unitCell_contract :
    ModeQuantumOn (fun _ : Unit => (1 / 4 : ℝ)) unitCell (fun _ => True)
      (fun _ => 1) 0 (1 / 2) := by
  constructor
  · intros; norm_num
  · intros; norm_num [unitCell]
  · intro m hm i _
    cases m <;> norm_num [unitCell] at *

theorem directed_execution :
    ∃ y, (some (unitCell .towardPositive ()) : Option ℝ) = some y ∧
      |y - 1 / 4| ≤ (FourMode.towardPositive.multiplier * 0) * |(1 / 4 : ℝ)| +
        FourMode.towardPositive.multiplier * (1 / 2) := by
  exact unitCell_contract.execution .towardPositive
    (show OperationRealizesOn (unitCell .towardPositive) some (unitCell .towardPositive)
      (fun _ => True) from ⟨fun _ _ => rfl⟩) trivial

/-- Reusing the nearest half-quantum budget would give a false directed bound. -/
theorem directed_needs_larger_budget :
    ¬ |unitCell .towardPositive () - 1 / 4| ≤
      (FourMode.nearestEven.multiplier * 0) * |(1 / 4 : ℝ)| +
        FourMode.nearestEven.multiplier * (1 / 2) := by
  norm_num [unitCell, FourMode.multiplier]

end FP.Adapters.ModeTests
