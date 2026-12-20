import NumericalAdapters.Safety
namespace NumericalAdapters.Safety.Tests

private def unknown : Trace Unit Bool :=
  ⟨false,[⟨(),none,some 0,false,none⟩]⟩

example : check .finite unknown = true ∧ check .noFlush unknown = false ∧
    check (.clear .invalid) unknown = false := by decide

example (p : Property) (xs : Trace Nat Bool) (k : Bool → Trace Nat Unit)
    (h : check p xs = true) (hk : check p (k xs.value) = true) :
    ∀ r ∈ (xs.andThen k).sites, Holds p r := composed _ _ _ h hk

end NumericalAdapters.Safety.Tests

/-- info: 'NumericalAdapters.Safety.site_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Safety.site_sound

/-- info: 'NumericalAdapters.Safety.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Safety.sound

/-- info: 'NumericalAdapters.Safety.check_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Safety.check_bind

/-- info: 'NumericalAdapters.Safety.composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Safety.composed
