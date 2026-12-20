import NumericalAdapters.ModeSelection

namespace NumericalAdapters.ModeSelectionTests

def evenOnly : ModeProvider (fun _ => Nat) where
  supports m := m = .nearestEven
  available _ := inferInstance
  supply _ _ := 7

example : evenOnly.lookup .nearestAway = none := by decide +kernel
example : evenOnly.lookup .nearestEven = some 7 := by decide +kernel
example : Mode.nearestAway.legacy? = none := rfl

def plan : ModePlan Nat :=
  ModePlan.set (ModePlan.uniform .towardNegative) 2 .towardPositive

def picker : ModeProvider (fun _ => Mode) := ModeProvider.total (fun m => m)
example : [1,2,3].map (picker.select plan (fun _ => trivial)) =
    [.towardNegative, .towardPositive, .towardNegative] := by decide +kernel

end NumericalAdapters.ModeSelectionTests

/-- info: 'NumericalAdapters.FourMode.legacy_promote' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FourMode.legacy_promote

/-- info: 'NumericalAdapters.Mode.legacy_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Mode.legacy_iff

/-- info: 'NumericalAdapters.ModePlan.at_site' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ModePlan.at_site

/-- info: 'NumericalAdapters.ModePlan.elsewhere' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ModePlan.elsewhere

/-- info: 'NumericalAdapters.ModeProvider.lookup_supported' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ModeProvider.lookup_supported

/-- info: 'NumericalAdapters.ModeProvider.lookup_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ModeProvider.lookup_none

/-- info: 'NumericalAdapters.ModeProvider.select_uniform' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ModeProvider.select_uniform
