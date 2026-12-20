import FP

/-! A binary32 list accumulated in binary64 and returned in binary32.
The generic mixed theorem works even for conversions that are inexact.
This example deliberately uses that conservative profile for both casts. -/
noncomputable section
namespace Examples.MixedSum
open FP.IEEE NumericalAdapters FPBackend.Bindings

def widen := convert fp32 fp64
def plus := add fp64
def narrow := convert fp64 fp32

def run (zero : fp64.Word) (xs : List fp32.Word) : fp32.Word :=
  narrow.run (MixedSum.accumulate widen plus zero xs)

theorem accuracy {zero : fp64.Word} {xs : List fp32.Word} {ys : List ℝ}
    (hz : fp64.decode? zero = some 0) (hx : ListRep fp32.decode? xs ys)
    (steps : FoldGuards (MixedSum.step widen plus) (MixedSum.site widen plus) 0 ys)
    (finalSite : narrow.guard (ys.foldl (MixedSum.step widen plus) 0)) :
    ∃ z, fp32.decode? (run zero xs) = some z ∧
      Error.MixedError fp32.format.unitRoundoff
        ((1 + fp32.format.unitRoundoff) *
          MixedSum.budget fp64.format.unitRoundoff (fp64.format.minSubnormal / 2)
            fp64.format.unitRoundoff (fp64.format.minSubnormal / 2) 0 0 ys +
          fp32.format.minSubnormal / 2) ys.sum z :=
  MixedSum.mixed widen plus narrow (convert_mixed fp32 fp64) (add_mixed fp64)
    fp64.format.unitRoundoff_pos.le fp32.format.unitRoundoff_pos.le
    (convert_mixed fp64 fp32) hz hx steps finalSite

end Examples.MixedSum

/-- info: 'Examples.MixedSum.accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Examples.MixedSum.accuracy
