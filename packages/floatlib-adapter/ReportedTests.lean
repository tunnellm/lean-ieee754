import FloatLibNumericalAdapter
import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog

namespace NumericalAdapters.FloatLibBackend.Rich.Tests
open FloatLib.Floats.Formats.BinaryInterchange

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
private def w (n : ℕ) : Model .binary32 := Model.ofNatBits n
private def plan := ModePlan.set (ModePlan.uniform .nearestEven) true .towardPositive

example (m : FourMode) :
    ((convert .binary32 .binary64).run m (w 0x80000001)).1 =
      Model.ofNatBits 0xb6a0000000000000 ∧
    ((convert .binary32 .binary64).run m (w 0x80000001)).2 .inexact = false := by
  cases m <;> decide +kernel

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.widenGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.widenGrid

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.widen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.widen

example : (binary .binary32 .add).supplier.lookup .nearestAway = none :=
  ((binary .binary32 .add).unsupported _).mpr rfl

example : ((binary .binary32 .add).supplier.select plan
    (by intro i; cases i <;> exact rfl) true).val.run (w 0x3f800000, w 0x33800000) =
    (binary .binary32 .add).run .towardPositive (w 0x3f800000, w 0x33800000) := rfl

example : ((binary .binary32 .add).run .towardPositive (w 0x3f800000, w 0x33800000)).1 =
    w 0x3f800001 ∧ ((binary .binary32 .add).run .nearestEven
      (w 0x3f800000, w 0x33800000)).1 = w 0x3f800000 := by decide +kernel

example : ((fma .binary32).run .towardZero (w 0, w 0x7f800000, w 0xffc00001)).2 .invalid =
    true ∧ ((binary .binary32 .div).run .towardNegative (w 0x3f800000,w 0x80000000)).2
      .divideByZero = true := by decide +kernel

example : ((binary .binary32 .sub).run .nearestEven (w 0, w 0x7f800001)).1 =
    w 0xffc00001 ∧ ((sqrt .binary32).run .nearestEven (w 0x80000000)).1 =
    w 0x80000000 := by decide +kernel

example : Model.nanPayload ((convert .binary32 .binary64).run .nearestEven
    (w 0x7fc00001)).1 = 1 := by decide +kernel

example (x y : Model .binary64) :
    (((binary .binary64 .mul).supplier.supply .nearestEven rfl).val.rich.apply
      (x,y)).finiteOnly = finiteDecode .binary64 (Model.mul x y) :=
  (binary .binary64 .mul).projection .nearestEven (x,y)

end NumericalAdapters.FloatLibBackend.Rich.Tests

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.raw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.raw

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.report_union' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.report_union

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.report_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.report_injective

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.conforms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.conforms

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.direction_bijective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.direction_bijective

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.sum_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.sum_flags

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.product_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.product_flags

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.quotient_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.quotient_flags

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.fused_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.fused_flags

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.root_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.root_flags

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.cast_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.cast_flags

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.Family.refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.Family.refines

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.Family.unsupported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.Family.unsupported

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.Family.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.Family.projection

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.Family.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.Family.selected

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.binary

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.sqrt

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.fma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.fma

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.convert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.convert

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.binaryProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.binaryProfile

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.sqrtProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.sqrtProfile

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.fmaProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.fmaProfile

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.castProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.castProfile

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.propagated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.propagated

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.cast_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.cast_nan

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.signed_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.signed_zero

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.quiet_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.quiet_payload

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.fused_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.fused_nan

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.root_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.root_nan

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.pair_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.pair_nan

/-- info: 'NumericalAdapters.FloatLibBackend.Rich.subtraction_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Rich.subtraction_nan
