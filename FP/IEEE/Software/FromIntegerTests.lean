import FP.IEEE.Software.FromInteger

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace FP.IEEE.Software.FromIntegerTests

private def modes : List RoundingMode :=
  [.nearestEven, .nearestAway, .towardZero, .towardPositive, .towardNegative]

example : (fromBits fp32 .towardNegative .signed 0#0).value.toNat = 0 ∧
    (fromBits fp64 .nearestEven .signed 1#1).value.toNat = 0xbff0000000000000 ∧
    (fromBits fp64 .nearestEven .unsigned 1#1).value.toNat = 0x3ff0000000000000 :=
  by decide +kernel

example : (modes.map fun m => (fromBits fp32 m .unsigned 16777217#25).value.toNat) =
    [0x4b800000, 0x4b800001, 0x4b800000, 0x4b800001, 0x4b800000] ∧
    (modes.map fun m => (fromBits fp64 m .signed (BitVec.ofInt 55 (-(2^53+1)))).value.toNat) =
    [0xc340000000000000, 0xc340000000000001, 0xc340000000000000,
     0xc340000000000000, 0xc340000000000001] := by decide +kernel

example : (fromBits fp32 .nearestEven .unsigned 16777217#25).flags .inexact = true ∧
    (fromBits fp32 .nearestEven .unsigned 16777218#25).flags .inexact = false ∧
    (fromBits fp64 .nearestEven .unsigned (BitVec.ofNat 54 (2^53+2))).flags .inexact = false :=
  by decide +kernel

private def overflow32 (n : ℕ) : List Bool :=
  modes.map fun m => (fromBits fp32 m .unsigned (BitVec.ofNat 129 n)).flags .overflow

example : overflow32 (2^128 - 2^104) = [false,false,false,false,false] ∧
    overflow32 (2^128 - 2^104 + 1) = [false,false,false,true,false] ∧
    overflow32 (2^128 - 2^103) = [true,true,false,true,false] ∧
    overflow32 (2^128) = [true,true,true,true,true] := by decide +kernel

example : (modes.map fun m =>
    (fromBits fp32 m .unsigned (BitVec.allOnes 128)).flags .overflow) =
      [true,true,false,true,false] ∧
    (modes.map fun m => (fromBits fp32 m .signed (BitVec.intMin 129)).flags .overflow) =
      [true,true,true,true,true] := by decide +kernel

private def overflow64 (n : ℕ) : List Bool :=
  modes.map fun m => (fromBits fp64 m .unsigned (BitVec.ofNat 1025 n)).flags .overflow

example : overflow64 (2^1024 - 2^971) = [false,false,false,false,false] ∧
    overflow64 (2^1024 - 2^971 + 1) = [false,false,false,true,false] ∧
    overflow64 (2^1024 - 2^970) = [true,true,false,true,false] ∧
    overflow64 (2^1024) = [true,true,true,true,true] := by decide +kernel

example : (modes.map fun m =>
    (fromBits fp64 m .unsigned (BitVec.allOnes 1024)).flags .overflow) =
      [true,true,false,true,false] ∧
    (modes.map fun m => (fromBits fp64 m .signed (BitVec.intMin 1025)).flags .overflow) =
      [true,true,true,true,true] := by decide +kernel

end FP.IEEE.Software.FromIntegerTests

/-- info: 'FP.IEEE.IntegerKind.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.IntegerKind.bounds

/-- info: 'FP.IEEE.IntegerKind.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.IntegerKind.endpoints

/-- info: 'FP.IEEE.Software.fromInteger_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.fromInteger_spec

/-- info: 'FP.IEEE.Software.fromBits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.fromBits_iff

/-- info: 'FP.IEEE.Software.fromInteger_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.fromInteger_zero

/-- info: 'FP.IEEE.Software.fromInteger_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.fromInteger_exact

/-- info: 'FP.IEEE.Software.fromInteger_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.fromInteger_clear

/-- info: 'FP.IEEE.Software.fromInteger_inexact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.fromInteger_inexact

/-- info: 'FP.IEEE.Software.fromInteger_no_underflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.fromInteger_no_underflow

/-- info: 'FP.IEEE.Software.fromInteger_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.fromInteger_overflow

/-- info: 'FP.IEEE.Software.integer_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.integer_representable

/-- info: 'FP.IEEE.Software.fromBits_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.fromBits_exact
