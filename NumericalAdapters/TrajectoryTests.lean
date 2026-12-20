import NumericalAdapters.Trajectory

namespace NumericalAdapters.TrajectoryTests
open Logged

private abbrev W := Observation Unit
private def input (s : Bool) : Logged Nat W := emit 0 (.zero s) FlagSet.clear
private def step (w : W) (i : Nat) : Logged Nat W :=
  match w with
  | .zero s => emit i (.infinity s) (.single .divideByZero)
  | .infinity s => emit i (.zero s) FlagSet.clear
  | _ => emit i w FlagSet.clear

example (s : Bool) : fold step (input s) [] = input s := rfl
example (s : Bool) : (fold step (input s) [1]).value.toReal? = none := rfl
example (s : Bool) : (fold step (input s) [1, 2]).value = .zero s := rfl
example : finish FlagSet.clear (fold step (input true) [1, 2]) .divideByZero = true := rfl
example : (bind (input true) fun v => emit 1 (v, v) FlagSet.clear).sites.map (·.site) =
    [0, 1] := rfl
example : finish FlagSet.clear (branch (Logged.pure true) (fun _ => input false)
    (fun _ => emit 2 (.nan false false ()) (.single .invalid))) .invalid = false := rfl
example : (tree (input false) (fun i => emit i (.zero true : W) FlagSet.clear)
    (fun x _ => step x 3) (.add (.input 2) (.input 1))).sites.map (·.site) = [2, 1, 3] := rfl

end NumericalAdapters.TrajectoryTests

/-- info: 'NumericalAdapters.Logged.Match.bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Logged.Match.bind

/-- info: 'NumericalAdapters.Logged.Match.branch' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Logged.Match.branch

/-- info: 'NumericalAdapters.Logged.Match.fold' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Logged.Match.fold

/-- info: 'NumericalAdapters.Logged.fold_value' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Logged.fold_value

/-- info: 'NumericalAdapters.Logged.Match.tree' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Logged.Match.tree

/-- info: 'NumericalAdapters.Logged.Match.flags' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Logged.Match.flags

/-- info: 'NumericalAdapters.Logged.Match.observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Logged.Match.observe

/-- info: 'NumericalAdapters.Logged.Match.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Logged.Match.finite
