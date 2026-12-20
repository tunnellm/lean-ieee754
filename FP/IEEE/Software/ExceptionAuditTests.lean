import FP.IEEE.Software.ExceptionAudit

namespace FP.IEEE.Software.Audit.Tests

-- A carry into the minimum normal can still be tiny when the precision
-- rounding before exponent restriction is just below that normal.
example : let a := mul fp32 .nearestEven 0x00800000 0x3f7fffff
    let b := mul fp32 .nearestEven 0x00800000 0x3f7ffffe
    a.value = 0x00800000 ∧ a.flags .underflow = true ∧ a.flags .inexact = true ∧
    b.value = 0x007fffff ∧ b.flags .underflow = false ∧ b.flags .inexact = false :=
  by decide +kernel

example : let env : Env := ⟨.towardZero, Flags.singleton .invalid⟩
    let first := env.run fun m => div fp64 m 0x3ff0000000000000 0x8000000000000000
    let second := first.2.run fun m => mul fp64 m 0x7fefffffffffffff 0x4000000000000000
    first.1 = 0xfff0000000000000 ∧ second.1 = 0x7fefffffffffffff ∧
    second.2.flags .divideByZero = true ∧ second.2.flags .invalid = true ∧
    second.2.flags .overflow = true ∧ second.2.flags .inexact = true ∧
    second.2.flags .underflow = false := by decide +kernel

example (env : Env) (a : fp32.Word) (b : fp64.Word) (e : Exception) :
    (env.run (fun m => mixedDiv fp32 fp64 fp32 m a b)).2.flags e = true ↔
      env.flags e = true ∨ (mixedDiv fp32 fp64 fp32 env.mode a b).flags e = true :=
  ((both.1.numeric.quotient fp32 fp64 a b).execution env).2.2 e
end FP.IEEE.Software.Audit.Tests

/-- info: 'FP.IEEE.Spec.RoundingFlags.overflow_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Spec.RoundingFlags.overflow_events

/-- info: 'FP.IEEE.Spec.RoundingFlags.tiny_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Spec.RoundingFlags.tiny_events

/-- info: 'FP.IEEE.Spec.RoundingFlags.exact_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Spec.RoundingFlags.exact_clear

/-- info: 'FP.IEEE.Software.Audit.arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.Audit.arithmetic

/-- info: 'FP.IEEE.Software.Audit.textResults' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.Audit.textResults

/-- info: 'FP.IEEE.Software.Audit.specials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.Audit.specials

/-- info: 'FP.IEEE.Software.Audit.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.Audit.both
