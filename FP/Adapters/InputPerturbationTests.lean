import FP.Adapters.InputPerturbations

namespace FP.Adapters.InputPerturbationTests

/-- A weak two-input subtraction law permits nonzero error at cancellation.
This is a contract counterexample, not a claim about IEEE subtraction. -/
theorem weak_subtraction_allows_cancellation_error {u : ℝ} (hu : 0 < u) :
    TwoInputWitness (fun a b => a - b) u 1 1 u u 0 ∧ u ≠ 1 - 1 := by
  constructor
  · refine ⟨by simp [abs_of_pos hu], by simpa using hu.le, ?_⟩
    ring
  · simpa using ne_of_gt hu

theorem relative_subtraction_forces_exact_cancellation
    {u x computed : ℝ} (h : FP.RelativeError u (x - x) computed) :
    computed = 0 := by
  obtain ⟨d, _, he⟩ := h
  simpa using he

end FP.Adapters.InputPerturbationTests
