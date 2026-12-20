import NumericalAdapters.Equivalence

namespace NumericalAdapters.Outcome.Tests

private def z (s : Bool) (f : Option FlagSet) : Outcome Bool Unit := ⟨s, .zero s, f⟩
private def bits : Observation.Encoding Bool Bool := ⟨id,id,fun _ => rfl⟩

example : Numerical (z false none) (z true none) ∧
    ¬Bitwise bits bits (z false none) (z true none) :=
  ⟨⟨0,rfl,rfl⟩,Bool.false_ne_true⟩

example : ¬ SameFlags (z false none) (z false none) := by simp [SameFlags,z]
example : ¬ SameFlags (z false (some FlagSet.clear)) (z false (some (.single .invalid))) := by
  rintro ⟨f,h,g⟩
  have he := congrFun (Option.some.inj (h.trans g.symm)) Signal.invalid
  contradiction

end NumericalAdapters.Outcome.Tests

/-- info: 'NumericalAdapters.Outcome.Agreement.numerical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Outcome.Agreement.numerical

/-- info: 'NumericalAdapters.Outcome.Agreement.bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Outcome.Agreement.bits

/-- info: 'NumericalAdapters.Outcome.Agreement.resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Outcome.Agreement.resume
