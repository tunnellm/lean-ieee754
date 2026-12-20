import FP.IEEE.Software.DecimalRoundTrip

namespace FP.IEEE.Software.DecimalFormattingTests

private def modes : List RoundingMode :=
  [.nearestEven, .nearestAway, .towardZero, .towardPositive, .towardNegative]

private def flags (f : Flags) : List Bool :=
  [f .invalid, f .divideByZero, f .overflow, f .underflow, f .inexact]

private def observe (out : Result String) : String × List Bool :=
  (out.value, flags out.flags)

private def clear : List Bool := [false, false, false, false, false]
private def inexact : List Bool := [false, false, false, false, true]

example : modes.map (fun m => observe (formatDecimal32 m 2 0x3fa00000)) =
    [("12e-1", inexact), ("13e-1", inexact), ("12e-1", inexact),
      ("13e-1", inexact), ("12e-1", inexact)] := by decide +kernel

example : modes.map (fun m => observe (formatDecimal32 m 2 0xbfa00000)) =
    [("-12e-1", inexact), ("-13e-1", inexact), ("-12e-1", inexact),
      ("-12e-1", inexact), ("-13e-1", inexact)] := by decide +kernel

-- One-digit halfway carry uses the larger magnitude. Two-digit carry
-- produces an even least significant digit and retains the trailing zero.
example : observe (formatDecimal32 .nearestEven 1 0x41180000) = ("1e1", inexact) ∧
    observe (formatDecimal32 .nearestEven 1 0xc1180000) = ("-1e1", inexact) ∧
    observe (formatDecimal32 .nearestEven 2 0x42c70000) = ("10e1", inexact) := by decide +kernel

example : observe (formatDecimal32 .nearestEven 5 0x3fa00000) = ("12500e-4", clear) ∧
    observe (formatDecimal64 .towardNegative 17 0x8000000000000000) = ("-0e0", clear) ∧
    observe (formatDecimal64 .towardPositive 17 0) = ("0e0", clear) := by decide +kernel

example : observe (formatDecimal32 .towardZero 9 0xff800000) = ("-inf", clear) ∧
    observe (formatDecimal32 .towardZero 9 0xffc0002a) = ("-nan(42)", clear) ∧
    observe (formatDecimal32 .towardZero 9 0xff80002a) = ("-snan(42)", clear) := by decide +kernel

private def observeParse (out : Option (Result fp32.Word)) : Option (Nat × List Bool) :=
  out.map fun r => (r.value.toNat, flags r.flags)

example : observeParse (parseDecimal32 .nearestEven (formatDecimal32 .nearestEven 9 0xffc0002a).value) =
      some (0xffc0002a, clear) ∧
    observeParse (parseDecimal32 .nearestEven (formatDecimal32 .nearestEven 9 0xff80002a).value) =
      some (0xffc0002a, [true, false, false, false, false]) := by decide +kernel

private def fp32Edges : List fp32.Word :=
  [0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x00800001,
    0x3f7fffff, 0x3f800000, 0x3f800001, 0x7f7fffff, 0xff7fffff]

private def fp64Edges : List fp64.Word :=
  [0, 0x8000000000000000, 1, 0x8000000000000001, 0x000fffffffffffff,
    0x0010000000000000, 0x0010000000000001, 0x3fefffffffffffff, 0x3ff0000000000000,
    0x3ff0000000000001, 0x7fefffffffffffff, 0xffefffffffffffff]

example : fp32Edges.all (fun w =>
    (parseDecimal32 .nearestAway (formatDecimal32 .nearestEven 9 w).value).map Result.value ==
      some w) = true := by decide +kernel

example : fp64Edges.all (fun w =>
    (parseDecimal64 .nearestEven (formatDecimal64 .nearestAway 17 w).value).map Result.value ==
      some w) = true := by decide +kernel

end FP.IEEE.Software.DecimalFormattingTests

/-- info: 'FP.IEEE.Text.renderExponent_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Text.renderExponent_exponent

/-- info: 'FP.IEEE.Text.renderSpecialString_grammar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Text.renderSpecialString_grammar

/-- info: 'FP.IEEE.Software.roundSignificantDecimal_carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundSignificantDecimal_carry

/-- info: 'FP.IEEE.Software.roundSignificantDecimal_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundSignificantDecimal_value

/-- info: 'FP.IEEE.Software.roundSignificantDecimal_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundSignificantDecimal_optimal

/-- info: 'FP.IEEE.Software.roundSignificantDecimal_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundSignificantDecimal_midpoint

/-- info: 'FP.IEEE.Software.renderFiniteDecimal_grammar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.renderFiniteDecimal_grammar

/-- info: 'FP.IEEE.Software.formatDecimal_finite_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.formatDecimal_finite_spec

/-- info: 'FP.IEEE.Software.formatDecimal_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.formatDecimal_digits

/-- info: 'FP.IEEE.Software.parse_formatDecimal_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.parse_formatDecimal_finite

/-- info: 'FP.IEEE.Software.parse_formatDecimal32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.parse_formatDecimal32

/-- info: 'FP.IEEE.Software.parse_formatDecimal64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.parse_formatDecimal64

/-- info: 'FP.IEEE.Software.parse_formatDecimal_quietNaN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.parse_formatDecimal_quietNaN

/-- info: 'FP.IEEE.Software.parse_formatDecimal_signalingNaN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.parse_formatDecimal_signalingNaN
