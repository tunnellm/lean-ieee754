import FP.Adapters.Division
namespace FP.Adapters.DivisionTests

theorem zero_denominator_rejected :
    ¬ Division.guard (fun _ => True) ((1 : ℝ), 0) := by
  simp [Division.guard]

theorem nonzero_does_not_supply_separation (mu : ℝ) (hm : 0 < mu) :
    Division.guard (fun _ => True) ((1 : ℝ), mu / 2) ∧ ¬ mu ≤ |mu / 2| := by
  have hp : 0 < mu / 2 := by positivity
  simp only [Division.guard, and_true, abs_of_pos hp]
  exact ⟨hp.ne', by linarith⟩

/-- Input perturbations and rounding residuals are all retained. The numeric case
attains the stated bound; dropping denominator transport would make it false. -/
theorem mixed_perturbed_quotient :
    |(3 : ℝ) - 1 / 1| ≤ 0 * |(5 / 4) / (1 / 2)| + 1 / 2 +
      ((1 / 4) * |(1 : ℝ)| + |(1 : ℝ)| * (1 / 2)) / ((1 / 2) * |(1 : ℝ)|) := by
  exact Division.mixed_quotient_transport
    (x := 1) (y := 1) (xh := 5 / 4) (yh := 1 / 2)
    (z := 3) (epsx := 1 / 4) (epsy := 1 / 2) (mu := 1 / 2) (u := 0) (eta := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [FP.MixedError])

end FP.Adapters.DivisionTests
