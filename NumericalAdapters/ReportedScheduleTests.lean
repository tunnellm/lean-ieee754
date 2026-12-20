import NumericalAdapters.ReportedSchedule
namespace NumericalAdapters.ReportedScheduleTests

example (s : Signal) (w : Bool) :
    Logged.finish (FlagSet.single s) (ReportedSchedule.pure (ι := Unit) w).log s = true := by
  simp [ReportedSchedule.pure, Logged.pure, Logged.finish, FlagSet.single, FlagSet.union]

end NumericalAdapters.ReportedScheduleTests

/-- info: 'NumericalAdapters.ReportedSchedule.value' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedSchedule.value

/-- info: 'NumericalAdapters.ReportedSchedule.order' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedSchedule.order

/-- info: 'NumericalAdapters.ReportedSchedule.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedSchedule.finish
