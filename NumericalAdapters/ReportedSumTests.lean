import NumericalAdapters.ReportedSum

namespace NumericalAdapters.ReportedSumTests
open FP ReportedSum Providers Profiles

private def decode (_ : Bool) : Option ℝ := some 0

private def rules : SiteSpec (Bool × Bool) Bool :=
  ⟨fun s w => w = (s.1 && !s.2),
   fun s w e => (e = .invalid ∧ w = true) ∨ (e = .inexact ∧ s.2 = true)⟩

private def add : { op : ReportedOp (Bool × Bool) Bool Unit decode // op.Refines rules } := by
  let op : ReportedOp (Bool × Bool) Bool Unit decode :=
    ⟨fun s =>
      let w := s.1 && !s.2
      (w, fun e => decide ((e = .invalid ∧ w = true) ∨ (e = .inexact ∧ s.2 = true))),
      ⟨Observation.zero, fun _ => rfl⟩⟩
  exact ⟨op, fun _ => rfl, fun _ _ => by simp [op, rules]⟩

private def padding : ReductionTree := .add (.input 0) (.add .zero (.input 0))
private def padded := tree add false (fun _ => true) padding

example : (sequential add false (fun _ => true) 0 0).log.value = false ∧
    (sequential add false (fun _ => true) 0 0).log.sites = [] := ⟨rfl, rfl⟩

example : let run := sequential add false (fun _ => true) 3 1
    let r := Logged.observe run.log add.val.reader (FlagSet.single .underflow)
    r.word = true ∧ r.observed = .zero true ∧ run.log.sites = [] :=
  ⟨rfl, rfl, rfl⟩

example : let run := sequential add false (fun _ => true) 0 2
    run.log.value = false ∧ run.log.sites.map FlagEvent.site = [()] := by decide +kernel

example : padded.log.value = true ∧
    padded.log.sites.map (fun e => (e.raised .inexact, e.raised .invalid)) =
      [(true,false), (false,true)] := by decide +kernel

example : padded.expected = [((), rules.raised (false,true) false),
    ((), rules.raised (true,false) true)] := rfl

example : let f := Logged.finish (FlagSet.single .underflow) padded.log
    f .inexact = true ∧ f .invalid = true ∧ f .underflow = true ∧ f .overflow = false :=
  by decide +kernel

private def profile : add.val.Profile (PairRep decode) :=
  ⟨fun _ => 0, fun s => s = (0,0), fun _ _ _ _ => rfl⟩

private theorem mixed : MixedProfile Spec.add profile.model profile.guard (fun _ => 0) (fun _ => 1) :=
  ⟨fun _ h => by
    change _ = (0,0) at h
    subst_vars
    norm_num [profile, Spec.add, Error.MixedError]⟩

example : ∃ z, (Logged.observe padded.log add.val.reader).finiteOnly = some z ∧ |z| ≤ 2 := by
  have h := (tree_bound add profile (zero := false) (a := fun _ => true) (x := fun _ => 0)
    padding FlagSet.clear rfl
    (fun _ _ => rfl) mixed ⟨trivial, ⟨trivial, trivial, rfl⟩, rfl⟩).2
  norm_num [padding, ReductionTree.leaves, ReductionTree.eval, Reduction.budget, profile] at h
  exact h

end NumericalAdapters.ReportedSumTests

/-- info: 'NumericalAdapters.ReportedSum.tree_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedSum.tree_log

/-- info: 'NumericalAdapters.ReportedSchedule.tree_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedSchedule.tree_log

/-- info: 'NumericalAdapters.ReportedSum.tree_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedSum.tree_word

/-- info: 'NumericalAdapters.ReportedSum.sequential_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedSum.sequential_word

/-- info: 'NumericalAdapters.ReportedSum.tree_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedSum.tree_order

/-- info: 'NumericalAdapters.ReportedSum.sequential_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedSum.sequential_order

/-- info: 'NumericalAdapters.ReportedSum.sequential_leaves' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedSum.sequential_leaves

/-- info: 'NumericalAdapters.ReportedSum.tree_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedSum.tree_bound

/-- info: 'NumericalAdapters.ReportedSum.sequential_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedSum.sequential_bound
