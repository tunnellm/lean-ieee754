import FP.IEEE.FlagGroups

namespace FP.IEEE.Env.Tests
private def start : Env := ⟨.towardPositive, Flags.singleton .invalid⟩
private def operation (_ : RoundingMode) : Result Bool := ⟨true,Flags.singleton .inexact⟩
private def check (mask : Flags) :=
  let saved := start.saveAllFlags
  let r := (start.lowerFlags mask).run operation
  let after := r.2.restoreFlags saved mask
  (r.2.testFlags mask,after.flags .invalid,after.flags .inexact,after.mode)

example : check Flags.empty = (false,true,true,.towardPositive) ∧
    check (fun _ => true) = (true,true,false,.towardPositive) ∧
    check (Flags.singleton .invalid) = (false,true,true,.towardPositive) := by decide +kernel
end FP.IEEE.Env.Tests

/-- info: 'FP.IEEE.Env.groups' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Env.groups

/-- info: 'FP.IEEE.Env.run_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Env.run_quiet

/-- info: 'FP.IEEE.Env.run_indicator' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Env.run_indicator

/-- info: 'FP.IEEE.Env.run_pair' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Env.run_pair

/-- info: 'FP.IEEE.Env.isolated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Env.isolated
