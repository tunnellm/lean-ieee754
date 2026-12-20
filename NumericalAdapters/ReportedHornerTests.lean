import NumericalAdapters.ReportedHorner

namespace NumericalAdapters.ReportedHornerTests
open ReportedHorner

private def decode (_ : Bool) : Option ℝ := some 0
private def rules (S : Type) (e : Signal) : SiteSpec S Bool :=
  ⟨fun _ w => w = true, fun _ _ f => f = e⟩

private def site (S : Type) (e : Signal) :
    { op : ReportedOp S Bool Unit decode // op.Refines (rules S e) } :=
  ⟨⟨fun _ => (true, FlagSet.single e), ⟨Observation.zero, fun _ => rfl⟩⟩,
   fun _ => rfl, fun _ _ => by simp [FlagSet.single, rules]⟩

private def sep := separate (site _ .underflow) (site _ .inexact)
    false false [false, true]
private def one := fused (site _ .invalid) false false [false, true]

example : sep.log.sites.map FlagEvent.site = [.product,.addition,.product,.addition] := rfl
example : one.log.sites.map FlagEvent.site = [.fused,.fused] := rfl
example : let f := Logged.finish (FlagSet.single .overflow) sep.log
    f .overflow = true ∧ f .underflow = true ∧ f .inexact = true ∧ f .invalid = false :=
  by decide +kernel
example : Logged.finish FlagSet.clear one.log .invalid = true := by decide +kernel
end NumericalAdapters.ReportedHornerTests

/-- info: 'NumericalAdapters.ReportedHorner.separate_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedHorner.separate_order

/-- info: 'NumericalAdapters.ReportedHorner.fused_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedHorner.fused_order

/-- info: 'NumericalAdapters.ReportedHorner.separate_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedHorner.separate_count

/-- info: 'NumericalAdapters.ReportedHorner.fused_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedHorner.fused_count

/-- info: 'NumericalAdapters.ReportedHorner.separate_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedHorner.separate_word

/-- info: 'NumericalAdapters.ReportedHorner.fused_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedHorner.fused_word

/-- info: 'NumericalAdapters.ReportedHorner.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedHorner.realizes

/-- info: 'NumericalAdapters.ReportedHorner.separate_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedHorner.separate_bound

/-- info: 'NumericalAdapters.ReportedHorner.fused_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedHorner.fused_bound
