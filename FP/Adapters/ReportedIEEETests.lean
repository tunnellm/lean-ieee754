import FP.Adapters.ReportedIEEE
import FP.Adapters.ReportedWidening
import FP.Adapters.SelectedBinary

/-- info: 'FP.Adapters.ReportedIEEE.widen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ReportedIEEE.widen

namespace FP.Adapters.ReportedIEEETests
open FP.IEEE Interchange NumericalAdapters ReportedIEEE

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

noncomputable example (m : Mode) : ((binary fp32 .add).supplier.supply m trivial).val.Profile
    (PairRep fp32.decode?) :=
  (binary fp32 .add).profile m (Selected.add fp32 m) rfl

example (m : Mode) (a b : fp32.Word) :
    ((binary fp32 .sub).supplier.supply m trivial).val.rich.finiteOnly (a, b) =
      fp32.decode? (Software.sub fp32 (ModeProfile.toIEEE m) a b).value :=
  ((binary fp32 .sub).op m).rich.projection _

example (m : Mode) (a b c : fp64.Word) :
    EventLog.restore (((fma fp64 fp64 fp64 fp64).supplier.supply m trivial).val.run (a,b,c)).2 =
      (Software.fma fp64 (ModeProfile.toIEEE m) a b c).flags :=
  EventLog.restore_observe _

example : (((convert fp32 fp64).op .towardZero).run 0x80000000#32).1.toNat =
    0x8000000000000000 := by decide +kernel

example : (((convert fp64 fp32).op .nearestAway).run 0x7ff0000000000001#64).2 .invalid =
    true := by decide +kernel

example : (((div fp32 fp32 fp32).op .towardPositive).run (0x3f800000#32, 0#32)).2
    .divideByZero = true := by decide +kernel

example : (((sqrt fp64 fp64).op .nearestEven).run 0xbff0000000000000#64).2 .invalid =
    true := by decide +kernel

example : (((mixed fp32 fp64 fp64 .mul).op .towardNegative).run
    (0#32, 0x7ff0000000000000#64)).2 .invalid = true := by decide +kernel

end FP.Adapters.ReportedIEEETests

/-- info: 'FP.Adapters.ReportedIEEE.Family.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ReportedIEEE.Family.profile

/-- info: 'FP.Adapters.ReportedIEEE.conforms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ReportedIEEE.conforms

/-- info: 'FP.Adapters.ReportedIEEE.fields_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ReportedIEEE.fields_agree

/-- info: 'FP.Adapters.ReportedIEEE.Family.refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ReportedIEEE.Family.refines

/-- info: 'FP.Adapters.ReportedIEEE.Family.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ReportedIEEE.Family.selected

/-- info: 'FP.Adapters.ReportedIEEE.binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ReportedIEEE.binary

/-- info: 'FP.Adapters.ReportedIEEE.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ReportedIEEE.mixed

/-- info: 'FP.Adapters.ReportedIEEE.div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ReportedIEEE.div

/-- info: 'FP.Adapters.ReportedIEEE.fma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ReportedIEEE.fma

/-- info: 'FP.Adapters.ReportedIEEE.sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ReportedIEEE.sqrt

/-- info: 'FP.Adapters.ReportedIEEE.convert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ReportedIEEE.convert
