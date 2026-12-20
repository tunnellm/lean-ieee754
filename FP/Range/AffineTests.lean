import FP.Range.Affine
import FP.Adapters.IEEE

namespace FP.Range.AffineTests
open NumericalAdapters FP.Adapters

def unitInterval : Interval := ⟨-1, 1⟩

example : (checkAffine (.ofFormat IEEE.binary32) unitInterval unitInterval unitInterval).isSome =
    true := by decide +kernel
example : (checkAffine (.ofFormat IEEE.binary64) unitInterval unitInterval unitInterval).isSome =
    true := by decide +kernel

example : checkAffineVector (.ofFormat IEEE.binary32) [] = some [] := rfl
example : checkAffineVector (.ofFormat IEEE.binary64) [] = some [] := rfl

/-- Arbitrary input words reuse a successful interval certificate to supply all
guards of the mixed affine bound, including the rounded-product addition site. -/
theorem certified_affine_execution {I : IEEE.Interchange} [I.Valid]
    {a b c : I.Word} {x y z : ℝ} {A B C J : Interval}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y) (hc : I.decode? c = some z)
    (hx : A.Contains x) (hy : B.Contains y) (hz : C.Contains z)
    (hcert : checkAffine (.ofFormat I.format) A B C = some J) :
    ∃ r, (nearestEvenExecution I).decode ((nearestEvenExecution I).mulAdd a b c) = some r ∧
      |r - (x * y + z)| ≤
        (1 + I.format.unitRoundoff) *
          (I.format.unitRoundoff * |x * y| + I.format.minSubnormal / 2) +
        I.format.unitRoundoff * |x * y + z| + I.format.minSubnormal / 2 := by
  have hs := (checkAffine_sound I.format hx hy hz hcert).1
  exact (nearestEven_mixed_contracts I.format).mulAdd_bound (nearestEven_realizes I)
    I.format.unitRoundoff_pos.le ha hb hc hs.1 hs.2

end FP.Range.AffineTests
