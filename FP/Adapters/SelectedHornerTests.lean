import FP.Adapters.SelectedHorner
namespace FP.Adapters.Selected.Horner.Tests
open FP.IEEE FP.Range NumericalAdapters

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private def one : Interval := ⟨1,1⟩
private def succeeds (F : Format) (m : Mode) :=
  (checkSeparate F m one one [one]).isSome &&
  (FusedRange.checkFold (params F m) one one [one]).isSome

example (m : Mode) : succeeds binary32 m = true ∧ succeeds binary64 m = true := by
  cases m <;> decide +kernel

example : (checkSeparate binary32 .towardPositive one (Interval.symmetric (2^128)) [one]).isSome =
    false := by decide +kernel

example : (result fp32 .nearestEven false 0x3f7ffffe#32 0x3f800001#32 [0xbf800000#32]).word.toNat =
    0 ∧ (result fp32 .nearestEven true 0x3f7ffffe#32 0x3f800001#32 [0xbf800000#32]).word.toNat =
    0xa8800000 := by decide +kernel

example : (result fp64 .towardNegative true 0x7ff0000000000000#64 0#64 [0#64]).flags.map
    (· .invalid) = some true := by decide +kernel

end FP.Adapters.Selected.Horner.Tests

/-- info: 'FP.Adapters.Selected.Horner.cast_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Horner.cast_factor

/-- info: 'FP.Adapters.Selected.Horner.cast_u' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Horner.cast_u

/-- info: 'FP.Adapters.Selected.Horner.cast_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Horner.cast_eta

/-- info: 'FP.Adapters.Selected.Horner.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Horner.nonneg

/-- info: 'FP.Adapters.Selected.Horner.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Horner.cover

/-- info: 'FP.Adapters.Selected.Horner.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Horner.check

/-- info: 'FP.Adapters.Selected.Horner.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Horner.sound

/-- info: 'FP.Adapters.Selected.Horner.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Horner.realizes

/-- info: 'FP.Adapters.Selected.Horner.flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Horner.flags

/-- info: 'FP.Adapters.Selected.Horner.separate_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Horner.separate_bound

/-- info: 'FP.Adapters.Selected.Horner.fused_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Horner.fused_bound
