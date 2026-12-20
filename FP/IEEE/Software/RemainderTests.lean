import FP.IEEE.Software.Remainder

/-! Kernel regressions for same-format IEEE remainder. -/
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace FP.IEEE.Software.Tests

private def flags (r : Result α) : List Bool :=
  [.invalid, .divideByZero, .overflow, .underflow, .inexact].map r.flags

/-- Midpoint quotients of both parities, with negative operands as well. -/
example : (remainder fp32 0x3f800000 0x40000000).value = 0x3f800000#32 ∧
    (remainder fp32 0x40400000 0x40000000).value = 0xbf800000#32 ∧
    (remainder fp32 0x40a00000 0x40000000).value = 0x3f800000#32 ∧
    (remainder fp32 0xc0400000 0x40000000).value = 0x3f800000#32 ∧
    (remainder fp32 0x40400000 0xc0000000).value = 0xbf800000#32 ∧
    (remainder fp64 0x0028000000000000 0x0020000000000000).value =
      0x8010000000000000#64 := by decide +kernel

/-- The nearest-even residual of a normal dividend can be the least subnormal. -/
example : (remainder fp64 0x0010000000000001 3).value = 0x8000000000000001#64 ∧
    flags (remainder fp64 0x0010000000000001 3) = [false, false, false, false, false] ∧
    (remainder fp64 3 2).value = 0x8000000000000001#64 ∧
    (remainder fp64 5 2).value = 1#64 ∧
    (remainder fp32 0x00800000 3).value = 0x80000001#32 ∧
    flags (remainder fp32 0x00800000 3) = [false, false, false, false, false] := by decide +kernel

example : (remainder fp32 0x80000000 0x3f800000).value = 0x80000000#32 ∧
    (remainder fp32 0xc0800000 0xc0000000).value = 0x80000000#32 ∧
    (remainder fp64 0xffefffffffffffff 1).value = 0x8000000000000000#64 ∧
    flags (remainder fp64 0xffefffffffffffff 1) = [false, false, false, false, false] := by
  decide +kernel

/-- Infinite divisors return the finite dividend word, including its zero sign. -/
example : (remainder fp32 0x80000000 0x7f800000).value = 0x80000000#32 ∧
    (remainder fp64 0x8000000000000001 0xfff0000000000000).value = 0x8000000000000001#64 ∧
    flags (remainder fp64 0x8000000000000001 0xfff0000000000000) =
      [false, false, false, false, false] := by decide +kernel

example : (remainder fp32 0x3f800000 0x80000000).value = 0x7fc00000#32 ∧
    flags (remainder fp32 0x3f800000 0x80000000) = [true, false, false, false, false] ∧
    flags (remainder fp32 0 0) = [true, false, false, false, false] ∧
    (remainder fp64 0xfff0000000000000 0x3ff0000000000000).value = 0x7ff8000000000000#64 ∧
    flags (remainder fp64 0xfff0000000000000 0x7ff0000000000000) =
      [true, false, false, false, false] := by decide +kernel

/-- Quiet NaNs precede invalid operand dispatch, and signaling NaNs retain their payload. -/
example : (remainder fp32 0xffc00123 0).value = 0xffc00123#32 ∧
    flags (remainder fp32 0xffc00123 0) = [false, false, false, false, false] ∧
    (remainder fp64 0x7ff8000000000456 0xfff0000000000123).value = 0xfff8000000000123#64 ∧
    flags (remainder fp64 0x7ff8000000000456 0xfff0000000000123) =
      [true, false, false, false, false] ∧
    (remainder fp32 0x7f800123 0xff800456).value = 0x7fc00123#32 ∧
    (remainder fp32 0xffc00123 0x7fc00456).value = 0xffc00123#32 ∧
    flags (remainder fp64 0x7ff0000000000000 0xfff8000000000123) =
      [false, false, false, false, false] := by decide +kernel

/-- All five active modes preserve the same result and the previously raised flag. -/
example : ([.nearestEven, .nearestAway, .towardZero, .towardPositive, .towardNegative].map
    fun m =>
      let (w, env) := (Env.mk m (Flags.singleton .overflow)).run
        (fun _ => remainder fp32 0x40400000 0x40000000)
      (w.toNat, flags ⟨w, env.flags⟩)) =
    List.replicate 5 (0xbf800000, [false, false, true, false, false]) := by decide +kernel

end FP.IEEE.Software.Tests

/-- info: 'FP.IEEE.Spec.nearestEvenQuotient_roundEven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.nearestEvenQuotient_roundEven

/-- info: 'FP.IEEE.Spec.remainder_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.remainder_representable

/-- info: 'FP.IEEE.Software.remainder_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.remainder_spec

/-- info: 'FP.IEEE.Software.remainder_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.remainder_flags
