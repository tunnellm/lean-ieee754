import NumericalAdapters.Sticky

namespace NumericalAdapters.StickyTests
open Logged FlagSet

def twice : Logged Nat Nat :=
  Logged.bind (emit 1 5 (single .underflow)) fun x =>
    emit 1 (x + 1) (single .underflow)

example : twice.sites.length = 2 ∧ finish (single .overflow) twice .underflow = true ∧
    finish (single .overflow) twice .overflow = true ∧ flags twice .invalid = false := by
  decide +kernel

example : finish (single .inexact) (Logged.pure 3 : Logged Nat Nat) .inexact = true := rfl

def skipped : Logged Nat Nat :=
  branch (emit 0 false (single .inexact))
    (fun _ => emit 1 0 (single .invalid)) (fun _ => emit 2 3 (single .divideByZero))

example : skipped.value = 3 ∧ flags skipped .invalid = false ∧
    flags skipped .divideByZero = true ∧ flags skipped .inexact = true ∧
    skipped.sites.map FlagEvent.site = [0, 2] := by decide +kernel

example : combine none (some clear) = none := rfl
example : combine (some clear) (some clear) ≠ none := by simp [combine]

end NumericalAdapters.StickyTests

/-- info: 'NumericalAdapters.FlagSet.combine_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FlagSet.combine_assoc

/-- info: 'NumericalAdapters.Logged.bind_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Logged.bind_assoc

/-- info: 'NumericalAdapters.Logged.flags_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Logged.flags_bind

/-- info: 'NumericalAdapters.Logged.finish_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Logged.finish_bind

/-- info: 'NumericalAdapters.Logged.finish_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Logged.finish_iff

/-- info: 'NumericalAdapters.Logged.no_spurious' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Logged.no_spurious
