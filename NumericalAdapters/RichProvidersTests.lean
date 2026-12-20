import NumericalAdapters.RichProviders

namespace NumericalAdapters.Providers.RichTests

private def zero : Binding (fun (_ : Bool) (x : ℝ) => x = 0) (fun (_ : Bool) => some 0) :=
  ⟨id, fun _ => True, id, fun _ _ h _ => congrArg some h.symm⟩

private def reader : Observation.Reader Bool Unit (fun _ => some 0) :=
  ⟨Observation.zero, fun _ => rfl⟩

example (s : Bool) : ((zero.withReader reader).apply s).observed = .zero s := rfl
example (s : Bool) : ((zero.withReader reader).apply s).flags = none := rfl
example : (zero.withReader reader).finiteOnly = zero := rfl

end NumericalAdapters.Providers.RichTests

/-- info: 'NumericalAdapters.Providers.RichBinding.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Providers.RichBinding.projection

/-- info: 'NumericalAdapters.Providers.RichBinding.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Providers.RichBinding.transfer

/-- info: 'NumericalAdapters.Providers.Binding.withReader_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Providers.Binding.withReader_finite

/-- info: 'NumericalAdapters.Providers.Binding.withReader_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Providers.Binding.withReader_unknown
