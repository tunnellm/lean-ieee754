import FP.Adapters.Scalar
import FP.IEEE.Software.FMA

/-! Schedule regressions: gradual underflow makes separately rounded multiply/add
different from FMA, so execution transfer must retain the stored product. -/
namespace FP.Adapters.Tests
open FP.IEEE FP.IEEE.Software

noncomputable def execution32 : NumericalAdapters.ScalarExecution fp32.Word where
  decode := fp32.decode?
  add := fun a b => (Software.add fp32 .nearestEven a b).value
  mul := fun a b => (Software.mul fp32 .nearestEven a b).value

noncomputable def execution64 : NumericalAdapters.ScalarExecution fp64.Word where
  decode := fp64.decode?
  add := fun a b => (Software.add fp64 .nearestEven a b).value
  mul := fun a b => (Software.mul fp64 .nearestEven a b).value

example :
    (execution32.mulAdd 0x00800000#32 0x33800000#32 0x00000001#32).toNat = 1 := by
  decide +kernel

example :
    (Software.fma fp32 .nearestEven 0x00800000#32 0x33800000#32 0x00000001#32).value.toNat = 2 := by
  decide +kernel

example :
    (execution64.mulAdd 0x0010000000000000#64 0x3ca0000000000000#64 0x0000000000000001#64).toNat = 1 := by
  decide +kernel

example :
    (Software.fma fp64 .nearestEven 0x0010000000000000#64 0x3ca0000000000000#64
      0x0000000000000001#64).value.toNat = 2 := by
  decide +kernel

end FP.Adapters.Tests
