import FP.Adapters.Arithmetic
namespace FP.Adapters.ArithmeticTests
open FP.IEEE NumericalAdapters

noncomputable example (I : Interchange) [I.Valid] (m : Mode) :
    Providers.Binary I.decode? := (Arithmetic.mk (I := I) m).add.finiteOnly

example (x : fp32.Word) : True := by
  let p : Arithmetic fp32 := ⟨.nearestAway⟩
  fail_if_success
    have _ : Providers.Binary fp32.decode? := p.add
  fail_if_success
    have _ : ModeProfile.toIEEE p.mode = .nearestEven := rfl
  fail_if_success
    have _ : (p.sqrt.apply x).flags = some FlagSet.clear := rfl
  trivial

end FP.Adapters.ArithmeticTests

/-- info: 'FP.Adapters.Arithmetic.finite_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Arithmetic.finite_add

/-- info: 'FP.Adapters.Arithmetic.mulAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Arithmetic.mulAdd
