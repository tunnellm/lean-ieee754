import NumericalAdapters.ZeroOutput

namespace NumericalAdapters.ZeroOutputTests
open Error

example : MixedError (1 / 4) (3 / 8) (1 / 2) 0 := by
  rw [mixed_zero_iff]
  norm_num

example : ¬ MixedError (1 / 4) (1 / 4) (1 / 2) 0 := by
  rw [mixed_zero_iff]
  norm_num

example : ¬ RelativeError (1 / 4) (-1 / 2) 0 :=
  not_relative_zero (by norm_num) (by norm_num)

example : RelativeError 1 (1 / 2) 0 := ⟨-1, by norm_num, by norm_num⟩

end NumericalAdapters.ZeroOutputTests

/-- info: 'NumericalAdapters.Error.mixed_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Error.mixed_zero_iff

/-- info: 'NumericalAdapters.Error.not_relative_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Error.not_relative_zero

/-- info: 'NumericalAdapters.Providers.Binding.floor_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Providers.Binding.floor_of_zero

/-- info: 'NumericalAdapters.Providers.Binding.not_relative_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Providers.Binding.not_relative_of_zero
