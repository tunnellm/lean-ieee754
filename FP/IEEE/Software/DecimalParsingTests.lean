import FP.IEEE.Software.DecimalParsing

namespace FP.IEEE.Software.Tests
open Text

private def modes : List RoundingMode :=
  [.nearestEven, .nearestAway, .towardZero, .towardPositive, .towardNegative]

private def localFlags (f : Flags) : List Bool :=
  [f .invalid, f .divideByZero, f .overflow, f .underflow, f .inexact]

private def observe (I : Interchange) [I.Valid] (mode : RoundingMode) (s : String) :
    Option (Nat × List Bool) :=
  (parseDecimal I mode s).map fun out => (out.value.toNat, localFlags out.flags)

private def words (I : Interchange) [I.Valid] (s : String) : List (Option Nat) :=
  modes.map fun mode => (parseDecimal I mode s).map fun out => out.value.toNat

private def flagsFor (I : Interchange) [I.Valid] (s : String) : List (Option (List Bool)) :=
  modes.map fun mode => (parseDecimal I mode s).map fun out => localFlags out.flags

private def clear : List Bool := [false, false, false, false, false]
private def inexact : List Bool := [false, false, false, false, true]
private def tiny : List Bool := [false, false, false, true, true]
private def huge : List Bool := [false, false, true, false, true]

-- Both point forms, both exponent marker cases, and fractional trailing zeros.
example :
    parseDecimalToken "+1.E-2" = some (false, .finite 1 (-2)) ∧
    parseDecimalToken "-.00050e+2" = some (true, .finite 50 (-3)) ∧
    parseDecimalToken "123" = some (false, .finite 123 0) := by decide +kernel

example : observe fp32 .nearestEven "+1.25E-1" = some (0x3e000000, clear) ∧
    observe fp64 .towardNegative "+.125" = some (0x3fc0000000000000, clear) := by decide +kernel

-- Exact halfway rationals separate nearest-even from nearest-away in both targets.
private def tie32 := "1.000000059604644775390625"
private def tie64 := "1.00000000000000011102230246251565404236316680908203125"

example : words fp32 tie32 =
    [some 0x3f800000, some 0x3f800001, some 0x3f800000, some 0x3f800001, some 0x3f800000] ∧
    flagsFor fp32 tie32 = List.replicate 5 (some inexact) := by decide +kernel

example : words fp64 tie64 =
    [some 0x3ff0000000000000, some 0x3ff0000000000001, some 0x3ff0000000000000,
     some 0x3ff0000000000001, some 0x3ff0000000000000] ∧
    flagsFor fp64 tie64 = List.replicate 5 (some inexact) := by decide +kernel

example : observe fp32 .nearestEven (toString ((5 : Nat)^149) ++ "e-149") = some (1, clear) ∧
    observe fp64 .nearestEven "5e-324" = some (1, tiny) := by decide +kernel

-- Scales well outside machine integer ranges, including written signed zeros.
private def extreme := "1234567890123456789012345678901234567890"

example : words fp32 ("-0.000E+" ++ extreme) = List.replicate 5 (some 0x80000000) ∧
    flagsFor fp32 ("-0.000E+" ++ extreme) = List.replicate 5 (some clear) ∧
    words fp64 ("-0.000e-" ++ extreme) = List.replicate 5 (some 0x8000000000000000) ∧
    flagsFor fp64 ("-0.000e-" ++ extreme) = List.replicate 5 (some clear) := by decide +kernel

example : words fp32 ("1e" ++ extreme) =
    [some 0x7f800000, some 0x7f800000, some 0x7f7fffff, some 0x7f800000, some 0x7f7fffff] ∧
    flagsFor fp32 ("1e" ++ extreme) = List.replicate 5 (some huge) := by decide +kernel

example : words fp64 ("-1e" ++ extreme) =
    [some 0xfff0000000000000, some 0xfff0000000000000, some 0xffefffffffffffff,
     some 0xffefffffffffffff, some 0xfff0000000000000] ∧
    flagsFor fp64 ("-1e" ++ extreme) = List.replicate 5 (some huge) := by decide +kernel

example : words fp32 ("-1e-" ++ extreme) =
    [some 0x80000000, some 0x80000000, some 0x80000000, some 0x80000000, some 0x80000001] ∧
    flagsFor fp32 ("-1e-" ++ extreme) = List.replicate 5 (some tiny) := by decide +kernel

example : words fp64 ("1e-" ++ extreme) = [some 0, some 0, some 0, some 1, some 0] ∧
    flagsFor fp64 ("1e-" ++ extreme) = List.replicate 5 (some tiny) := by decide +kernel

-- A long coefficient can offset a large negative scale or dominate it.
private def longCoefficient := "1" ++ String.ofList (List.replicate 180 '0')

set_option maxRecDepth 3000 in
example : observe fp32 .nearestEven (longCoefficient ++ "e-180") =
      some (0x3f800000, clear) ∧
    observe fp32 .nearestEven (longCoefficient ++ "e-1") = some (0x7f800000, huge) ∧
    observe fp32 .towardPositive (longCoefficient ++ "e-400") = some (1, tiny) := by decide +kernel

example : observe fp32 .nearestEven "-iNf" = some (0xff800000, clear) ∧
    observe fp64 .towardZero "+InFiNiTy" = some (0x7ff0000000000000, clear) ∧
    observe fp32 .towardNegative "-NaN(4194303)" = some (0xffffffff, clear) ∧
    observe fp64 .towardPositive "-NaN(2251799813685247)" = some (0xffffffffffffffff, clear) ∧
    observe fp64 .nearestAway "+sNaN(042)" =
      some (0x7ff800000000002a, [true, false, false, false, false]) ∧
    observe fp32 .nearestEven "-sNaN" =
      some (0xffc00000, [true, false, false, false, false]) := by decide +kernel

example : (parseDecimal32 .nearestEven "nan(4194304)").isNone = true ∧
    (parseDecimal64 .nearestEven "nan(2251799813685248)").isNone = true ∧
    observe fp64 .nearestEven "nan(4194304)" = some (0x7ff8000000400000, clear) := by decide +kernel

private def malformed : List String :=
  ["", "-", ".", "+.", ".e2", "1e", "1e+", "1e+-1", "1.2.3", "1_2", "0x1p0",
   "１２", " 1", "1 ", "1\n", "1e2x", "--inf", "inf(2)", "nan()", "nan(-1)",
   "nan((1))", "NaN(1)tail", "snan(１)", "nan (1)", "nann"]

example : malformed.all (fun s => (parseDecimal32 .nearestEven s).isNone) = true ∧
    malformed.all (fun s => (parseDecimal64 .towardZero s).isNone) = true := by decide +kernel

end FP.IEEE.Software.Tests

/-- info: 'FP.IEEE.Text.scanDigits_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Text.scanDigits_iff

/-- info: 'FP.IEEE.Text.scanSign_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FP.IEEE.Text.scanSign_iff

/-- info: 'FP.IEEE.Text.scanSignificand_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Text.scanSignificand_iff

/-- info: 'FP.IEEE.Text.parseExponent_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Text.parseExponent_iff

/-- info: 'FP.IEEE.Text.parseSpecial_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Text.parseSpecial_iff

/-- info: 'FP.IEEE.Text.specialResult_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Text.specialResult_nan

/-- info: 'FP.IEEE.Software.decimalOrder_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.decimalOrder_bounds

/-- info: 'FP.IEEE.Software.roundDecimal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundDecimal_eq

/-- info: 'FP.IEEE.Software.parseDecimalToken_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.parseDecimalToken_iff

/-- info: 'FP.IEEE.Software.parseDecimal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.parseDecimal_iff

/-- info: 'FP.IEEE.Software.parseDecimal_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.parseDecimal_none_iff

/-- info: 'FP.IEEE.Software.parseDecimal_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.parseDecimal_of_zero
