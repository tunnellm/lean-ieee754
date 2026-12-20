import FP.Adapters.Version

namespace FP.Adapters.Binding.Tests
open FP.IEEE Interchange Software

example : (is754version1985, is754version2008, is754version2019) =
    (false, false, true) := by decide +kernel

example : (formatDecimalBasic32 .nearestEven 9 0x7f800001).value = "snan" ∧
    (formatDecimalBasic32 .nearestEven 9 0x7f800001).flags .invalid = false := by decide +kernel

example (env : Env) :
    env.run (fun _ => Result.pure is754version2019) = (true, env) := (quiet env).2.2

end FP.Adapters.Binding.Tests

/-- info: 'FP.Adapters.Binding.binary2019' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Binding.binary2019

/-- info: 'FP.Adapters.Binding.version1985_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Binding.version1985_iff

/-- info: 'FP.Adapters.Binding.version2008_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Binding.version2008_iff

/-- info: 'FP.Adapters.Binding.version2019_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Binding.version2019_iff

/-- info: 'FP.Adapters.Binding.quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Binding.quiet

/-- info: 'FP.Adapters.Binding.conformance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Binding.conformance
