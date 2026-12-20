import FP.Adapters.Multiplication
namespace FP.Adapters.MultiplicationTests
open NumericalAdapters

/-- A mixed law can admit a nonzero exact product rounded to zero. -/
theorem mixed_zero_product_execution :
    ∃ y, (some (0 : ℝ) : Option ℝ) = some y ∧
      FP.MixedError (1 / 2) (1 / 4) ((1 / 2) * (1 / 2)) y := by
  apply Multiplication.execution_mixed
    (round := fun _ => 0) (guard := fun z => z = 1 / 4)
    (execute := fun _ => (0 : ℝ)) (decode := some) (u := 1 / 2) (eta := 1 / 4)
    (i := (1 / 2, 1 / 2))
  · exact ⟨fun _ _ => rfl⟩
  · constructor
    intro z hz
    rw [hz]
    norm_num [FP.MixedError]
  · norm_num [Multiplication.exact]

theorem same_zero_result_not_relative :
    ¬ FP.RelativeError (1 / 2) ((1 / 2) * (1 / 2)) 0 := by
  rintro ⟨d, hd, he⟩
  rw [abs_le] at hd
  nlinarith [hd.1]

end FP.Adapters.MultiplicationTests
