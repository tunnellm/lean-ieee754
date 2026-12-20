import NumericalAdapters.ReportedMixed

namespace NumericalAdapters.ReportedMixedTests
open ReportedMixed

private def decode (_ : Bool) : Option ℝ := some 0
private def rules (S : Type) (e : Signal) : SiteSpec S Bool :=
  ⟨fun _ w => w = true, fun _ _ f => f = e⟩

private def site (S : Type) (e : Signal) :
    { op : ReportedOp S Bool Unit decode // op.Refines (rules S e) } :=
  ⟨⟨fun _ => (true, FlagSet.single e), ⟨Observation.zero, fun _ => rfl⟩⟩,
   fun _ => rfl, fun _ _ => by simp [FlagSet.single, rules]⟩


private def sample := run (site Bool .invalid) (site _ .underflow) (site _ .inexact) false

example : (sample []).log.sites.map FlagEvent.site = [.narrow] := rfl
example : (sample [true,false]).log.sites.map FlagEvent.site =
    [.widen,.add,.widen,.add,.narrow] := rfl
example : let f := Logged.finish (FlagSet.single .overflow) (sample [false]).log
    f .overflow = true ∧ f .underflow = true ∧ f .invalid = true ∧ f .inexact = true :=
  by decide +kernel

end NumericalAdapters.ReportedMixedTests

/-- info: 'NumericalAdapters.ReportedMixed.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedMixed.raw

/-- info: 'NumericalAdapters.ReportedMixed.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedMixed.bound

/-- info: 'NumericalAdapters.ReportedMixed.order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedMixed.order
