import FP.Adapters.ArithmeticAudit

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace FP.Adapters.ArithmeticAuditTests
open FP.IEEE Software ArithmeticAudit

example (m : RoundingMode) (a : fp32.Word) (b : fp64.Word) (c : fp32.Word)
    (r : Result fp64.Word) :
    Spec.Fma fp32 fp64 fp32 fp64 m a b c r ↔ r = mixedFma fp32 fp64 fp32 fp64 m a b c :=
  fma_iff a b c

example : (convert fp64 fp64 .towardNegative 0xfff0000000000123#64).value.toNat =
    0xfff8000000000123 ∧
    (convert fp64 fp64 .towardNegative 0xfff0000000000123#64).flags .invalid = true :=
  by decide +kernel

example : (sub fp32 .nearestEven 0x7fc00001#32 0xff800005#32).value.toNat = 0xffc00005 ∧
    (sub fp32 .nearestEven 0x7fc00001#32 0xff800005#32).flags .invalid = true :=
  by decide +kernel

example : (mixedFma fp32 fp64 fp32 fp64 .towardNegative
    0x3f800000#32 0x3ff0000000000000#64 0xbf800000#32).value.toNat =
    0x8000000000000000 := by decide +kernel

end FP.Adapters.ArithmeticAuditTests

/-- info: 'FP.IEEE.Software.rounded_zero_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.rounded_zero_word

/-- info: 'FP.IEEE.Software.exact_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.exact_zero

/-- info: 'FP.Adapters.ArithmeticAudit.binary_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.binary_zero

/-- info: 'FP.Adapters.ArithmeticAudit.fused_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.fused_zero

/-- info: 'FP.Adapters.ArithmeticAudit.fused_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.fused_invalid

/-- info: 'FP.Adapters.ArithmeticAudit.mixed_nan_source' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.mixed_nan_source

/-- info: 'FP.Adapters.ArithmeticAudit.fused_nan_source' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.fused_nan_source

/-- info: 'FP.IEEE.Software.finite_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.finite_word

/-- info: 'FP.Adapters.ArithmeticAudit.quiet_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.quiet_word

/-- info: 'FP.IEEE.Software.rounded_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.rounded_word

/-- info: 'FP.Adapters.ArithmeticAudit.invalid_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.invalid_word

/-- info: 'FP.Adapters.ArithmeticAudit.converted_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.converted_nan

/-- info: 'FP.Adapters.ArithmeticAudit.binary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.binary_iff

/-- info: 'FP.Adapters.ArithmeticAudit.mixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.mixed_iff

/-- info: 'FP.Adapters.ArithmeticAudit.division_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.division_iff

/-- info: 'FP.Adapters.ArithmeticAudit.fma_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.fma_iff

/-- info: 'FP.Adapters.ArithmeticAudit.sqrt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.sqrt_iff

/-- info: 'FP.Adapters.ArithmeticAudit.conversion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.conversion_iff

/-- info: 'FP.Adapters.ArithmeticAudit.nonzero_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.nonzero_sign

/-- info: 'FP.Adapters.ArithmeticAudit.convert_self_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.convert_self_finite

/-- info: 'FP.IEEE.Software.rounding_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.rounding_unique

/-- info: 'FP.Adapters.ArithmeticAudit.convert_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ArithmeticAudit.convert_self
