import FP.IEEE.Software.BasicText

namespace FP.IEEE.Software.BasicTextTests
open Interchange

private def flags (f : Flags) : List Bool :=
  [f .invalid, f .divideByZero, f .overflow, f .underflow, f .inexact]

private def clear : List Bool := [false, false, false, false, false]
private def invalid : List Bool := [true, false, false, false, false]

private def observe {I : Interchange} (out : Result String)
    (parse : String → Option (Result I.Word)) :
    String × List Bool × Option (Nat × List Bool) :=
  (out.value, flags out.flags, (parse out.value).map fun r => (r.value.toNat, flags r.flags))

private def inputs32 : List fp32.Word := [0x7fc0002a, 0xffc0002a, 0x7f80002a, 0xff80002a]
private def inputs64 : List fp64.Word :=
  [0x7ff800000000002a, 0xfff800000000002a, 0x7ff000000000002a, 0xfff000000000002a]

private def expected32 : List (String × List Bool × Option (Nat × List Bool)) :=
  [("nan", clear, some (0x7fc00000, clear)), ("-nan", clear, some (0xffc00000, clear)),
    ("snan", clear, some (0x7fc00000, invalid)), ("-snan", clear, some (0xffc00000, invalid))]

private def expected64 : List (String × List Bool × Option (Nat × List Bool)) :=
  [("nan", clear, some (0x7ff8000000000000, clear)),
    ("-nan", clear, some (0xfff8000000000000, clear)),
    ("snan", clear, some (0x7ff8000000000000, invalid)),
    ("-snan", clear, some (0xfff8000000000000, invalid))]

example :
    inputs32.map (fun w => observe (formatDecimalBasic32 .nearestEven 9 w)
      (parseDecimal32 .towardPositive)) = expected32 := by decide +kernel

example :
    inputs64.map (fun w => observe (formatDecimalBasic64 .towardNegative 17 w)
      (parseDecimal64 .towardZero)) = expected64 := by decide +kernel

example :
    inputs32.map (fun w => observe (formatHexBasic32 .nearestAway (some 0) w)
      (parseHex32 .nearestEven)) = expected32 := by decide +kernel

example :
    inputs64.map (fun w => observe (formatHexBasic64 .towardZero none w)
      (parseHex64 .nearestAway)) = expected64 := by decide +kernel

-- The payload-bearing formatters still reparse with the written payload.
example :
    observe (formatDecimal32 .nearestEven 9 0x7fc0002a) (parseDecimal32 .nearestEven) =
      ("nan(42)", clear, some (0x7fc0002a, clear)) ∧
    observe (formatHex32 .nearestEven none 0x7f80002a) (parseHex32 .nearestEven) =
      ("snan(42)", clear, some (0x7fc0002a, invalid)) ∧
    observe (formatDecimal64 .nearestEven 17 0xfff000000000002a) (parseDecimal64 .nearestEven) =
      ("-snan(42)", clear, some (0xfff800000000002a, invalid)) ∧
    observe (formatHex64 .nearestEven none 0xfff800000000002a) (parseHex64 .nearestEven) =
      ("-nan(42)", clear, some (0xfff800000000002a, clear)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end FP.IEEE.Software.BasicTextTests

/-- info: 'FP.IEEE.Software.formatDecimalBasic_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.formatDecimalBasic_nan

/-- info: 'FP.IEEE.Software.formatHexBasic_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.formatHexBasic_nan

/-- info: 'FP.IEEE.Software.formatDecimalBasic_of_not_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.formatDecimalBasic_of_not_nan

/-- info: 'FP.IEEE.Software.formatHexBasic_of_not_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.formatHexBasic_of_not_nan

/-- info: 'FP.IEEE.Software.parse_formatDecimalBasic_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.parse_formatDecimalBasic_nan

/-- info: 'FP.IEEE.Software.parse_formatHexBasic_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.parse_formatHexBasic_nan

/-- info: 'FP.IEEE.Software.basicNaN_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.basicNaN_word_spec
