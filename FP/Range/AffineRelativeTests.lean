import FP.Range.AffineRelative
import FP.Adapters.IEEE

namespace FP.Range.AffineRelativeTests
open NumericalAdapters FP.Adapters FP.IEEE

def normalEdge32 : Interval := ⟨(2 : ℚ) ^ (-126 : ℤ) + (2 : ℚ) ^ (-149 : ℤ),
  (2 : ℚ) ^ (-126 : ℤ) + (2 : ℚ) ^ (-149 : ℤ)⟩
def normalNeg32 : Interval := ⟨-(2 : ℚ) ^ (-126 : ℤ), -(2 : ℚ) ^ (-126 : ℤ)⟩
def one : Interval := ⟨1, 1⟩

/-- Cancellation has a passing upper certificate and a failing lower certificate. -/
example : (checkAffine (.ofFormat binary32) normalEdge32 one normalNeg32).isSome = true := by
  decide +kernel
example : (checkAffineRelative (.ofFormat binary32) ((2 : ℚ) ^ binary32.emin)
    normalEdge32 one normalNeg32).isSome = false := by decide +kernel

example : checkAffineRelative (.ofFormat binary32) ((2 : ℚ) ^ binary32.emin)
    .zero .zero .zero = some .zero := by decide +kernel
example : checkAffineRelative (.ofFormat binary64) ((2 : ℚ) ^ binary64.emin)
    .zero .zero .zero = some .zero := by decide +kernel

/-- All three input words have normal exponents; cancellation stores minSubnormal. -/
example :
    fp32.exponent 0x00800001#32 = 1 ∧
    fp32.exponent 0x3f800000#32 = 127 ∧
    fp32.exponent 0x80800000#32 = 1 ∧
    ((nearestEvenExecution fp32).mulAdd 0x00800001#32 0x3f800000#32 0x80800000#32).toNat = 1 := by
  decide +kernel
example :
    fp64.exponent 0x0010000000000001#64 = 1 ∧
    fp64.exponent 0x3ff0000000000000#64 = 1023 ∧
    fp64.exponent 0x8010000000000000#64 = 1 ∧
    ((nearestEvenExecution fp64).mulAdd
      0x0010000000000001#64 0x3ff0000000000000#64 0x8010000000000000#64).toNat = 1 := by
  decide +kernel

theorem certified_relative_affine {I : Interchange} [I.Valid]
    {a b c : I.Word} {x y z : ℝ} {A B C J : Interval}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y) (hc : I.decode? c = some z)
    (hx : A.Contains x) (hy : B.Contains y) (hz : C.Contains z)
    (hcert : checkAffineRelative (.ofFormat I.format)
      ((2 : ℚ) ^ I.format.emin) A B C = some J) :
    ∃ p r deltaMul deltaAdd : ℝ,
      (nearestEvenExecution I).decode ((nearestEvenExecution I).mul a b) = some p ∧
      (nearestEvenExecution I).decode ((nearestEvenExecution I).mulAdd a b c) = some r ∧
      |deltaMul| ≤ I.format.unitRoundoff ∧ p = (x * y) * (1 + deltaMul) ∧
      |deltaAdd| ≤ I.format.unitRoundoff ∧ r = (p + z) * (1 + deltaAdd) := by
  have hs := (checkAffineRelative_sound I.format hx hy hz hcert).1
  exact (nearestEven_relative_contracts I.format).mulAdd_witness
    (nearestEven_relative_realizes I) ha hb hc hs.1 hs.2

end FP.Range.AffineRelativeTests
