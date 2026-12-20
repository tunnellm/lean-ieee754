import NumericalAdapters.Outcomes

namespace FP.Adapters.OutcomeTests
open NumericalAdapters

/-- Equal real values alone cannot establish equality of operation flags. -/
theorem equal_values_do_not_give_flags :
    ((1 : ℝ), true).1 = ((1 : ℝ), false).1 ∧
      ¬OutcomeAgreementOn (fun r : ℝ × Bool => r.1) (fun r : ℝ × Bool => r.1)
        (fun r (_ : Unit) => r.2 = true) (fun r (_ : Unit) => r.2 = true)
        (fun _ : Unit => ((1 : ℝ), true)) (fun _ : Unit => ((1 : ℝ), false))
        (fun _ => True) := by
  refine ⟨rfl, ?_⟩
  intro h
  have hf : false = true := (h.flag () trivial ()).mp rfl
  cases hf

end FP.Adapters.OutcomeTests
