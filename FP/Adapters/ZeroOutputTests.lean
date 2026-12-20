import FP.Adapters.IEEEMultiplicationTests
import FP.Adapters.Bindings
import NumericalAdapters.ZeroOutput

namespace FP.Adapters.ZeroOutputTests
open FP.IEEE NumericalAdapters NumericalAdapters.Providers NumericalAdapters.FPBackend.Bindings

/-- An actual execution refutes a pure relative profile on the full no-overflow domain. -/
private theorem refute (I : Interchange) [I.Valid] (a b : I.Word) (x y : ℚ)
    (ha : (Interchange.Datum.decode I a).toRat? = some x)
    (hb : (Interchange.Datum.decode I b).toRat? = some y)
    (hz : (Interchange.Datum.decode I (Software.binary I .mul .nearestEven a b).value).toRat? = some 0)
    (hp : 0 < (x : ℝ) * y) (hg : (x : ℝ) * y < I.format.overflowThreshold)
    (hu : I.format.unitRoundoff < 1) :
    ¬ Profiles.RelativeProfile Providers.Spec.mul (mul I).model (mul I).guard
        (fun _ => I.format.unitRoundoff) := by
  apply (mul I).not_relative_of_zero (s := (a,b)) (x := ((x : ℝ), (y : ℝ)))
  · change I.decode? a = some (x : ℝ) ∧ I.decode? b = some (y : ℝ)
    rw [← Interchange.Datum.toRat?_decode, ← Interchange.Datum.toRat?_decode, ha, hb]
    exact ⟨rfl, rfl⟩
  · change |(x : ℝ) * y| < I.format.overflowThreshold
    rwa [abs_of_pos hp]
  · change I.decode? (Software.binary I .mul .nearestEven a b).value = some 0
    rw [← Interchange.Datum.toRat?_decode, hz]
    simp
  · exact hp.ne'
  · exact hu

theorem product32 :
    (Software.binary fp32 .mul .nearestEven (53*2^23) (51*2^23)).value = 0 ∧
    (Software.binary fp32 .mul .nearestEven (53*2^23) (51*2^23)).flags .underflow = true ∧
    (Software.binary fp32 .mul .nearestEven (53*2^23) (51*2^23)).flags .inexact = true := by
  decide +kernel

theorem no_relative32 :
    ¬ Profiles.RelativeProfile Providers.Spec.mul (mul fp32).model (mul fp32).guard
        (fun _ => fp32.format.unitRoundoff) := by
  apply refute fp32 (53*2^23) (51*2^23) (1/2^74) (1/2^76)
    (by decide +kernel) (by decide +kernel)
    IEEEMultiplicationTests.normal_inputs_underflow32.2.2
  · norm_num
  · change _ < binary32.overflowThreshold
    norm_num [Format.overflowThreshold, binary32]
  · change binary32.unitRoundoff < 1
    norm_num

theorem product64 :
    (Software.binary fp64 .mul .nearestEven (486*2^52) (485*2^52)).value = 0 ∧
    (Software.binary fp64 .mul .nearestEven (486*2^52) (485*2^52)).flags .underflow = true ∧
    (Software.binary fp64 .mul .nearestEven (486*2^52) (485*2^52)).flags .inexact = true := by
  decide +kernel

theorem no_relative64 :
    ¬ Profiles.RelativeProfile Providers.Spec.mul (mul fp64).model (mul fp64).guard
        (fun _ => fp64.format.unitRoundoff) := by
  apply refute fp64 (486*2^52) (485*2^52) (1/2^537) (1/2^538)
    (by decide +kernel) (by decide +kernel)
    IEEEMultiplicationTests.normal_inputs_underflow64.2.2
  · norm_num
  · change _ < binary64.overflowThreshold
    norm_num [Format.overflowThreshold, binary64]
    have lower (n : ℕ) : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have upper (n : ℕ) : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (lower n)
    have h := mul_le_mul (upper 537) (upper 538) (by positivity) zero_le_one
    refine h.trans_lt ?_
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by norm_num) (lower 971)
      zero_le_one (by norm_num)
  · change binary64.unitRoundoff < 1
    norm_num

end FP.Adapters.ZeroOutputTests

/-- info: 'FP.Adapters.ZeroOutputTests.product32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ZeroOutputTests.product32

/-- info: 'FP.Adapters.ZeroOutputTests.no_relative32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ZeroOutputTests.no_relative32

/-- info: 'FP.Adapters.ZeroOutputTests.product64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ZeroOutputTests.product64

/-- info: 'FP.Adapters.ZeroOutputTests.no_relative64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ZeroOutputTests.no_relative64
