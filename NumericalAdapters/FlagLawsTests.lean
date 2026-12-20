import NumericalAdapters.FlagLaws

namespace NumericalAdapters.FlagLawsTests
open Logged

example (spec : Signal → Prop) : ¬ Reports none spec := fun h => h.known rfl
example : Reports (some FlagSet.clear) (fun _ => False) :=
  ⟨_, rfl, by simp [FlagSet.clear]⟩

private theorem one (s : Signal) : Reports (some (FlagSet.single s)) (· = s) :=
  ⟨_, rfl, by simp [FlagSet.single]⟩

private def choose (b : Bool) : Logged Nat Nat :=
  branch (emit 1 b (FlagSet.single .inexact))
    (fun _ => emit 1 10 (FlagSet.single .underflow))
    (fun _ => emit 2 20 (FlagSet.single .invalid))

private theorem choices (b : Bool) : ReportsTrace (choose b)
    [(1, (· = .inexact)), (if b then 1 else 2,
      (· = if b then .underflow else .invalid))] := by
  cases b
  · exact (ReportsTrace.emit 1 false (one .inexact)).bind
      (k := fun c => if c then emit 1 10 (FlagSet.single .underflow)
        else emit 2 20 (FlagSet.single .invalid))
      (ReportsTrace.emit 2 20 (one .invalid))
  · exact (ReportsTrace.emit 1 true (one .inexact)).bind
      (k := fun c => if c then emit 1 10 (FlagSet.single .underflow)
        else emit 2 20 (FlagSet.single .invalid))
      (ReportsTrace.emit 1 10 (one .underflow))

example (e : Signal) : finish (FlagSet.single .divideByZero) (choose true) e = true ↔
    e = .divideByZero ∨ e = .inexact ∨ e = .underflow := by
  rw [(choices true).finish]
  simp [FlagSet.single]

example : ¬ ReportsTrace (choose true) [(1, (· = .inexact))] := by
  intro h
  have he := h.finish FlagSet.clear .underflow
  have hh : finish FlagSet.clear (choose true) .underflow = true := by decide +kernel
  simpa [FlagSet.clear] using he.mp hh

example : Reports (some (fun e => if FlagSet.single .overflow e then
      FlagSet.single .overflow e else FlagSet.single .invalid e))
    (fun e => if FlagSet.single .overflow e then e = .overflow else e = .invalid) :=
  (one .invalid).restore (one .overflow) _

end NumericalAdapters.FlagLawsTests

/-- info: 'NumericalAdapters.Reports.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Reports.unique
/-- info: 'NumericalAdapters.Reports.combine' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Reports.combine
/-- info: 'NumericalAdapters.Reports.restore' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Reports.restore
/-- info: 'NumericalAdapters.RichOp.ReportsOn.thenOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.RichOp.ReportsOn.thenOp
/-- info: 'NumericalAdapters.Logged.ReportsTrace.branch' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Logged.ReportsTrace.branch
/-- info: 'NumericalAdapters.Logged.ReportsTrace.finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Logged.ReportsTrace.finish
