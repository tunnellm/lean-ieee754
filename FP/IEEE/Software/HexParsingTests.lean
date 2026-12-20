import FP.IEEE.Software.HexParsing

namespace FP.IEEE.Software.HexTests
open Text

private def modes : List RoundingMode :=
  [.nearestEven, .nearestAway, .towardZero, .towardPositive, .towardNegative]

private def localFlags (f : Flags) : List Bool :=
  [f .invalid, f .divideByZero, f .overflow, f .underflow, f .inexact]

private def observe (I : Interchange) [I.Valid] (mode : RoundingMode) (s : String) :
    Option (Nat × List Bool) :=
  (parseHex I mode s).map fun out => (out.value.toNat, localFlags out.flags)

private def words (I : Interchange) [I.Valid] (s : String) : List (Option Nat) :=
  modes.map fun mode => (parseHex I mode s).map fun out => out.value.toNat

private def flagsFor (I : Interchange) [I.Valid] (s : String) : List (Option (List Bool)) :=
  modes.map fun mode => (parseHex I mode s).map fun out => localFlags out.flags

private def clear : List Bool := [false, false, false, false, false]
private def inexact : List Bool := [false, false, false, false, true]
private def tiny : List Bool := [false, false, false, true, true]
private def huge : List Bool := [false, false, true, false, true]

example : parseHexToken "-0X.AFp+4" = some (true, .finite 175 (-4)) ∧
    parseHexToken "+0xa.P-1" = some (false, .finite 10 (-1)) := by decide +kernel

example : words fp32 "0x1.000001p0" =
    [some 0x3f800000,some 0x3f800001,some 0x3f800000,some 0x3f800001,some 0x3f800000] ∧
    flagsFor fp32 "0x1.000001p0" = List.replicate 5 (some inexact) := by decide +kernel

example : words fp64 "-0x1.00000000000008p0" =
    [some 0xbff0000000000000,some 0xbff0000000000001,some 0xbff0000000000000,
      some 0xbff0000000000000,some 0xbff0000000000001] := by decide +kernel

example : observe fp64 .nearestEven "0X1P-1074" = some (1,clear) ∧
    observe fp32 .nearestAway "0x1p-150" = some (1,tiny) ∧
    observe fp64 .towardPositive "0x1p-99999999999999999" = some (1,tiny) ∧
    observe fp32 .towardZero "-0x1p99999999999999999" = some (0xff7fffff,huge) ∧
    observe fp32 .nearestEven "-0x0p99999999999999999" = some (0x80000000,clear) :=
  by decide +kernel

example : observe fp32 .towardNegative "-InF" = some (0xff800000,clear) ∧
    observe fp64 .nearestAway "-sNaN(42)" =
      some (0xfff800000000002a,[true,false,false,false,false]) := by decide +kernel

example : ["0x", "0x.p0", "0x1", "0x1P-", "1p0", "0x+1P2", "0x1pF", "0x1.2.3p0",
    "0x0p0 ", "NaN(2251799813685248)"].all (fun s =>
      (parseHex32 .nearestEven s).isNone && (parseHex64 .towardZero s).isNone) = true :=
  by decide +kernel

end FP.IEEE.Software.HexTests

/-- info: 'FP.IEEE.Software.hexOrder_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.hexOrder_bounds

/-- info: 'FP.IEEE.Software.roundHex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.roundHex_eq

/-- info: 'FP.IEEE.Software.parseHexToken_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.parseHexToken_iff

/-- info: 'FP.IEEE.Software.parseHex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.parseHex_iff

/-- info: 'FP.IEEE.Software.parseHex_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.parseHex_none_iff

/-- info: 'FP.IEEE.Software.parseHex_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.parseHex_of_finite

/-- info: 'FP.IEEE.Software.parseHex_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.parseHex_of_zero

/-- info: 'FP.IEEE.Software.parseHex_of_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.parseHex_of_special
