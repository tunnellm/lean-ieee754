import NumericalAdapters.Decisions
namespace FP.Adapters.DecisionTests
open NumericalAdapters.Decisions

theorem domain_exit_does_not_select_zero :
    branch none (some (0 : ℝ)) (some 1) = none ∧
      branch none (some (0 : ℝ)) (some 1) ≠ some 0 :=
  ⟨rfl, by simp [branch]⟩

theorem false_skips_unavailable_right :
    shortAnd (fun _ : Unit => some false) (fun _ => none) () = some false := rfl

theorem true_requires_available_right :
    shortAnd (fun _ : Unit => some true) (fun _ => none) () = none := rfl

end FP.Adapters.DecisionTests
