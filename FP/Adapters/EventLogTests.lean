import FP.Adapters.EventLog

namespace FP.Adapters.EventLogTests
open FP.IEEE NumericalAdapters EventLog

def exampleRun (_ : RoundingMode) : Logged Nat Nat :=
  Logged.bind (record 0 (⟨1, Flags.singleton .invalid⟩ : Result Nat))
    fun n => record 1 (⟨n + n, Flags.singleton .inexact⟩ : Result Nat)

example : collapse (exampleRun .nearestAway) =
    (⟨1, Flags.singleton .invalid⟩ : Result Nat).bind
      (fun n => ⟨n + n, Flags.singleton .inexact⟩) := by
  simp only [exampleRun, collapse_bind, collapse_record]

example : let env : Env := ⟨.towardNegative, Flags.singleton .divideByZero⟩
          let r := env.run (fun m => collapse (exampleRun m))
          r.1 = 2 ∧ r.2.mode = .towardNegative ∧
          r.2.flags .invalid = true ∧ r.2.flags .divideByZero = true ∧
          r.2.flags .inexact = true ∧ r.2.flags .overflow = false ∧
          r.2.flags .underflow = false := by decide +kernel

end FP.Adapters.EventLogTests

/-- info: 'FP.Adapters.EventLog.collapse_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.EventLog.collapse_record

/-- info: 'FP.Adapters.EventLog.collapse_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.EventLog.collapse_bind

/-- info: 'FP.Adapters.EventLog.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.EventLog.run

/-- info: 'FP.Adapters.EventLog.run_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.EventLog.run_iff
