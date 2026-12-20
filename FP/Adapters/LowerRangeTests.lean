import FP.Adapters.Profiles
import NumericalAdapters.LowerRange
import FP.IEEE.Software.Arithmetic

noncomputable section
namespace FP.Adapters.LowerRangeTests
open NumericalAdapters LowerRange Normality FP.Adapters

theorem ieee_normal_inputs_can_cancel_to_subnormal :
    let a := (0x00800001#32 : BitVec 32)
    let b := (0x00800000#32 : BitVec 32)
    let r := FP.IEEE.Software.sub FP.IEEE.fp32 .nearestEven a b
    (FP.IEEE.Interchange.Datum.decode FP.IEEE.fp32 a).isNormal = true ∧
      (FP.IEEE.Interchange.Datum.decode FP.IEEE.fp32 b).isNormal = true ∧
      (FP.IEEE.Interchange.Datum.decode FP.IEEE.fp32 r.value).isSubnormal = true ∧
      r.flags .underflow = false := by decide +kernel

theorem individually_normal_inputs_can_cancel :
    (1 : ℝ) ≤ |(2 : ℝ)| ∧ (1 : ℝ) ≤ |(-2 + 1 / 4 : ℝ)| ∧
      |(2 : ℝ) + (-2 + 1 / 4)| < 1 := by norm_num

theorem additive_floor_reduces_margin :
    (1 - (1 / 4 : ℝ)) * 2 - 1 / 2 = 1 ∧
      (1 - (1 / 4 : ℝ)) * 2 - 1 = 1 / 2 := by norm_num

/-- A shared mixed product/cast lower bound: rounded execution supplies hd and
he, and all lower, upper/domain and precision conditions remain explicit. -/
theorem product_storage_margin {α : Type*} {decode : α → Option ℝ} {a : α}
    {x z y mx mz u eta minimum : ℝ}
    (hmz : 0 ≤ mz) (hx : mx ≤ |x|) (hz : mz ≤ |z|)
    (hd : decode a = some y) (hu : u ≤ 1)
    (he : FP.MixedError u eta (x * z) y)
    (hzero : x * z = 0 → y = 0)
    (hm : minimum ≤ (1 - u) * (mx * mz) - eta) :
    NormalStorage minimum decode a :=
  normal_storage_of_lower hd hu he hzero
    (fun _ => product_lower hmz hx hz) hm

end FP.Adapters.LowerRangeTests
