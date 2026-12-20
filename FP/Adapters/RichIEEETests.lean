import FP.Adapters.RichIEEE
import NumericalAdapters.FlagLaws
import FP.IEEE.Software.Arithmetic

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace FP.Adapters.RichIEEETests
open FP.IEEE Interchange NumericalAdapters RichIEEE

private def flags {W P : Type*} (r : Outcome W P) : Option (List Bool) :=
  r.flags.map fun f => [.invalid, .divideByZero, .overflow, .underflow, .inexact].map f

example : (reader fp32).read 0#32 = .zero false ∧
    (reader fp32).read 0x80000000#32 = .zero true ∧
    ((reader fp32).read 0#32).toReal? = some 0 ∧
    ((reader fp32).read 0x80000000#32).toReal? = some 0 := ⟨rfl, rfl, rfl, rfl⟩

example : (reader fp64).read 0#64 = .zero false ∧
    (reader fp64).read 0x8000000000000000#64 = .zero true ∧
    ((reader fp64).read 0#64).toReal? = some 0 ∧
    ((reader fp64).read 0x8000000000000000#64).toReal? = some 0 := ⟨rfl, rfl, rfl, rfl⟩

private theorem subnormal_read (I : Interchange) [I.Valid] (w : I.Word) (q : ℚ)
    (hclass : (Datum.decode I w).isSubnormal = true)
    (hvalue : (Datum.decode I w).fields.rationalValue = q) :
    (reader I).read w = .subnormal (q : ℝ) := by
  cases h : Datum.decode I w <;> rw [h] at hclass <;> try contradiction
  rw [h] at hvalue
  change ofDatum (Datum.decode I w) = _
  rw [h, ofDatum, hvalue]

example : (reader fp32).read 1#32 = .subnormal (((2 : ℚ)^(-149 : ℤ) : ℚ) : ℝ) ∧
    (reader fp32).read 0x007fffff#32 =
      .subnormal ((8388607 * (2 : ℚ)^(-149 : ℤ) : ℚ) : ℝ) ∧
    (reader fp32).read 0x80000001#32 = .subnormal ((-(2 : ℚ)^(-149 : ℤ) : ℚ) : ℝ) ∧
    (reader fp32).read 0x807fffff#32 =
      .subnormal ((-8388607 * (2 : ℚ)^(-149 : ℤ) : ℚ) : ℝ) := by
  refine ⟨subnormal_read _ _ _ ?_ ?_, subnormal_read _ _ _ ?_ ?_,
    subnormal_read _ _ _ ?_ ?_, subnormal_read _ _ _ ?_ ?_⟩ <;> decide +kernel

example : (reader fp64).read 1#64 = .subnormal (((2 : ℚ)^(-1074 : ℤ) : ℚ) : ℝ) ∧
    (reader fp64).read 0x000fffffffffffff#64 =
      .subnormal ((4503599627370495 * (2 : ℚ)^(-1074 : ℤ) : ℚ) : ℝ) ∧
    (reader fp64).read 0x8000000000000001#64 =
      .subnormal ((-(2 : ℚ)^(-1074 : ℤ) : ℚ) : ℝ) ∧
    (reader fp64).read 0x800fffffffffffff#64 =
      .subnormal ((-4503599627370495 * (2 : ℚ)^(-1074 : ℤ) : ℚ) : ℝ) := by
  refine ⟨subnormal_read _ _ _ ?_ ?_, subnormal_read _ _ _ ?_ ?_,
    subnormal_read _ _ _ ?_ ?_, subnormal_read _ _ _ ?_ ?_⟩ <;> decide +kernel

example : (reader fp32).read 0x7f800000#32 = .infinity false ∧
    (reader fp32).read 0xff800000#32 = .infinity true ∧
    ((reader fp32).read 0x7f800000#32).toReal? = none ∧
    ((reader fp32).read 0xff800000#32).toReal? = none := ⟨rfl, rfl, rfl, rfl⟩

example : (reader fp64).read 0x7ff0000000000000#64 = .infinity false ∧
    (reader fp64).read 0xfff0000000000000#64 = .infinity true ∧
    ((reader fp64).read 0x7ff0000000000000#64).toReal? = none ∧
    ((reader fp64).read 0xfff0000000000000#64).toReal? = none := ⟨rfl, rfl, rfl, rfl⟩

example : (reader fp32).read 0x7fc00123#32 = .nan false false 0x123#22 ∧
    (reader fp32).read 0x7fc00321#32 = .nan false false 0x321#22 ∧
    (reader fp32).read 0xff800456#32 = .nan true true 0x456#22 ∧
    ((reader fp32).read 0x7fc00123#32).toReal? = none ∧
    ((reader fp32).read 0xff800456#32).toReal? = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

example : (reader fp64).read 0x7ff8123456789abc#64 = .nan false false 0x123456789abc#51 ∧
    (reader fp64).read 0x7ff8000000000001#64 = .nan false false 1#51 ∧
    (reader fp64).read 0xfff0123456789abc#64 = .nan true true 0x123456789abc#51 ∧
    ((reader fp64).read 0x7ff8123456789abc#64).toReal? = none ∧
    ((reader fp64).read 0xfff0123456789abc#64).toReal? = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

private def add32 (w : fp32.Word) :=
  operation fp32 (Software.add fp32 .nearestEven w)

/-- A later signaling operand wins over an earlier quiet NaN. -/
example :
    let r := (add32 0x7fc00123#32).apply 0xff800456#32
    r.word.toNat = 0xffc00456 ∧ r.observed = .nan true false 0x456#22 ∧
    flags r = some [true, false, false, false, false] ∧ r.finiteOnly = none := by
  refine ⟨by decide +kernel, rfl, by decide +kernel, rfl⟩

/-- A continuation sees the quieted word and raises no new invalid flag. -/
example :
    let r := (add32 0x7fc00123#32).apply 0xff800456#32
    let next := add32 0x3f800000#32
    flags (next.apply r.word) = some [false, false, false, false, false] ∧
      flags (next.resume r) = some [true, false, false, false, false] ∧
      (next.resume r).word = r.word := by decide +kernel

example :
    let op := operation fp64 (Software.add fp64 .nearestEven 0x7ff8123456789abc#64)
    let r := op.apply 0xfff0000000000321#64
    let q := op.apply 0xfff8000000000321#64
    r.word.toNat = 0xfff8000000000321 ∧ r.observed = .nan true false 0x321#51 ∧
    flags r = some [true, false, false, false, false] ∧
    q.word.toNat = 0x7ff8123456789abc ∧ q.observed = .nan false false 0x123456789abc#51 ∧
    flags q = some [false, false, false, false, false] := by
  refine ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

/-- Both exact inputs round to the least normal word. The after-precision
tininess test distinguishes the two flag reports. -/
example :
    let op := operation fp32 (fun x => Software.roundWithMode fp32 .nearestEven x)
    let a := op.apply ((2 : ℚ)^(-126 : ℤ) - 3/8 * (2 : ℚ)^(-149 : ℤ))
    let b := op.apply ((2 : ℚ)^(-126 : ℤ) - 1/4 * (2 : ℚ)^(-149 : ℤ))
    a.word.toNat = 0x00800000 ∧ b.word = a.word ∧
    flags a = some [false, false, false, true, true] ∧
    flags b = some [false, false, false, false, true] := by decide +kernel

example :
    let op := operation fp64 (fun x => Software.roundWithMode fp64 .nearestEven x)
    let a := op.apply ((2 : ℚ)^(-1022 : ℤ) - 3/8 * (2 : ℚ)^(-1074 : ℤ))
    let b := op.apply ((2 : ℚ)^(-1022 : ℤ) - 1/4 * (2 : ℚ)^(-1074 : ℤ))
    a.word.toNat = 0x0010000000000000 ∧ b.word = a.word ∧
    flags a = some [false, false, false, true, true] ∧
    flags b = some [false, false, false, false, true] := by decide +kernel

/-- Directed overflow still raises its flags when the stored word is finite. -/
example :
    let op := operation fp32 (Software.mul fp32 .towardZero 0x7f7fffff#32)
    let r := op.apply 0x40000000#32
    r.finiteOnly.isSome = true ∧ Reports r.flags (fun e => e = .overflow ∨ e = .inexact) := by
  refine ⟨by decide +kernel, EventLog.observe
    (Software.mul fp32 .towardZero 0x7f7fffff#32 0x40000000#32).flags, rfl, ?_⟩
  intro e
  cases e <;> decide +kernel

example :
    let op := operation fp64 (Software.mul fp64 .towardZero 0x7fefffffffffffff#64)
    let r := op.apply 0x4000000000000000#64
    r.word.toNat = 0x7fefffffffffffff ∧ r.finiteOnly.isSome = true ∧
      flags r = some [false, false, true, false, true] := by decide +kernel

example :
    let env : Env := ⟨.towardNegative, Flags.singleton .divideByZero⟩
    let op := operation fp32 (fun mode => Software.sub fp32 mode 0x3f800000#32 0x3f800000#32)
    let r := op.apply env.mode
    let accumulated := FlagSet.combine (some (FP.Adapters.EventLog.observe env.flags)) r.flags
    r.word.toNat = 0x80000000 ∧ flags r = some [false, false, false, false, false] ∧
      flags { r with flags := accumulated } = some [false, true, false, false, false] := by
  decide +kernel

end FP.Adapters.RichIEEETests

/-- info: 'FP.Adapters.RichIEEE.ofDatum_toReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.RichIEEE.ofDatum_toReal

/-- info: 'FP.Adapters.RichIEEE.encoding_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.RichIEEE.encoding_roundtrip

/-- info: 'FP.Adapters.RichIEEE.encoding_datum_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.RichIEEE.encoding_datum_roundtrip

/-- info: 'FP.Adapters.RichIEEE.operation_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.RichIEEE.operation_word

/-- info: 'FP.Adapters.RichIEEE.operation_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.RichIEEE.operation_observed

/-- info: 'FP.Adapters.RichIEEE.operation_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.RichIEEE.operation_finite

/-- info: 'FP.Adapters.RichIEEE.operation_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.RichIEEE.operation_flag

/-- info: 'FP.Adapters.RichIEEE.operation_restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.RichIEEE.operation_restore

/-- info: 'FP.Adapters.RichIEEE.operation_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.RichIEEE.operation_bind

/-- info: 'FP.Adapters.RichIEEE.operation_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.RichIEEE.operation_env
