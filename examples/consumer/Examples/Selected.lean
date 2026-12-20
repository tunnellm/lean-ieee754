import FP.Adapters.Arithmetic

namespace Examples.Selected
open FP.IEEE FP.Adapters NumericalAdapters

/-- One selector supplies all seven operations, including a conversion
whose source can differ from the arithmetic format. -/
noncomputable def results (S I : Interchange) [S.Valid] [I.Valid] (m : Mode)
    (a b c : I.Word) (s : S.Word) :=
  let p : Arithmetic I := ⟨m⟩
  [p.add.apply (a,b), p.sub.apply (a,b), p.mul.apply (a,b), p.div.apply (a,b),
   p.sqrt.apply a, p.fma.apply (a,b,c), (p.convert S).apply s]

def modes : List Mode :=
  [.nearestEven, .nearestAway, .towardZero, .towardNegative, .towardPositive]

example (a b c : fp32.Word) (s : fp64.Word) :
    (modes.map fun m => (results fp64 fp32 m a b c s).length) = [7,7,7,7,7] := rfl

example (a b c : fp64.Word) (s : fp32.Word) :
    (modes.map fun m => (results fp32 fp64 m a b c s).length) = [7,7,7,7,7] := rfl

def plan : ModePlan Nat := ModePlan.set (ModePlan.uniform .towardNegative) 1 .towardPositive

example : (Arithmetic.atSite fp64 plan 0).mode = .towardNegative ∧
    (Arithmetic.atSite fp64 plan 1).mode = .towardPositive := ⟨rfl,rfl⟩

example (a b : fp32.Word) :
    let p := Arithmetic.atSite fp32 plan 1
    (p.add.apply (a,b)).finiteOnly = fp32.decode? (p.add.finiteOnly.run (a,b)) :=
  Arithmetic.finite_add _ a b

end Examples.Selected
