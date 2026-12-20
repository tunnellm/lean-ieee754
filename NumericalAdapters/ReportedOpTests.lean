import NumericalAdapters.ReportedOp
namespace NumericalAdapters.ReportedOpTests

private def decode (_ : Bool) : Option ℝ := some 0
private def reader : Observation.Reader Bool Unit decode := ⟨Observation.zero, fun _ => rfl⟩
private def signed (s : Bool) : ReportedOp Unit Bool Unit decode :=
  ⟨fun _ => (s, FlagSet.clear), reader⟩
private def bits : Observation.Encoding Bool Bool := ⟨id,id,fun _ => rfl⟩

private def rules (m : Mode) : SiteSpec Unit Bool :=
  ⟨fun _ b => b = decide (m = .towardNegative), fun _ _ _ => False⟩

private def supply : ReportedOp.Supplier Unit Bool Unit decode rules where
  supports m := m ≠ .nearestAway
  available _ := inferInstance
  supply m _ := ⟨signed (decide (m = .towardNegative)), fun _ => rfl,
    fun _ _ => by simp [signed, FlagSet.clear, rules]⟩

example : supply.lookup .nearestAway = none := (supply.lookup_none _).2 (fun h => h rfl)
example : ¬ (signed true).Refines (rules .nearestEven) := fun h => by
  have := h.word ()
  contradiction

private def plan := ModePlan.set (ModePlan.uniform .nearestEven) true .towardNegative
private theorem supported : ∀ i, supply.supports (plan i) := by
  intro i
  change plan i ≠ .nearestAway
  cases i <;> decide +kernel

example : ((supply.select plan supported true).val.record true ()).value = true ∧
    ((supply.select plan supported false).val.record false ()).value = false := ⟨rfl,rfl⟩

example : Outcome.Numerical ((signed true).rich.apply ()) ((signed false).rich.apply ()) ∧
    ¬ Outcome.Bitwise bits bits ((signed true).rich.apply ()) ((signed false).rich.apply ()) ∧
    Outcome.SameFlags ((signed true).rich.apply ()) ((signed false).rich.apply ()) :=
  ⟨⟨0,rfl,rfl⟩, fun h => Bool.noConfusion h, ⟨FlagSet.clear,rfl,rfl⟩⟩

private def reported : ReportedOp Unit Bool Unit decode :=
  ⟨fun _ => (true, FlagSet.single .inexact), reader⟩

example : Outcome.Bitwise bits bits ((signed true).rich.apply ()) (reported.rich.apply ()) ∧
    ¬ Outcome.SameFlags ((signed true).rich.apply ()) (reported.rich.apply ()) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨f,h,g⟩
  have he : FlagSet.clear = FlagSet.single .inexact := Option.some.inj (h.trans g.symm)
  have := congrFun he .inexact
  contradiction

example (p : (signed true).Profile (fun _ (_ : ℝ) => True)) :
    ¬ ∃ flags, ((p.binding.finiteOnly.withReader reader).apply ()).flags = some flags := by
  rintro ⟨_,h⟩
  contradiction

end NumericalAdapters.ReportedOpTests

/-- info: 'NumericalAdapters.ReportedOp.selected_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedOp.selected_transfer

/-- info: 'NumericalAdapters.ReportedOp.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedOp.observed
/-- info: 'NumericalAdapters.ReportedOp.Refines.event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedOp.Refines.event
/-- info: 'NumericalAdapters.ReportedOp.Refines.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedOp.Refines.chain
/-- info: 'NumericalAdapters.ReportedOp.Profile.same_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedOp.Profile.same_execution
/-- info: 'NumericalAdapters.ReportedOp.Profile.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedOp.Profile.transfer
/-- info: 'NumericalAdapters.ReportedOp.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedOp.selected
/-- info: 'NumericalAdapters.ReportedOp.unsupported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedOp.unsupported
/-- info: 'NumericalAdapters.ReportedOp.same_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedOp.same_flags
/-- info: 'NumericalAdapters.ReportedOp.numerical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedOp.numerical
/-- info: 'NumericalAdapters.ReportedOp.bitwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedOp.bitwise
