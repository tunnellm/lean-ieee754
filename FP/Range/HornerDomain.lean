import FP.Adapters.HornerDomain
import FP.Adapters.Parameters
import FP.Adapters.Accumulation

noncomputable section
namespace FP.Range.HornerDomain
open FP.Adapters NumericalAdapters FP.IEEE

theorem guardBox (F : Format) (hmin : F.minNormal ≤ 1 / 4)
    (hmax : 20 < F.overflowThreshold) : FP.Adapters.HornerDomain.GuardBox (safeGuards F) := by
  constructor
  · intro s x hslo hshi hx
    change F.Safe (s * x)
    rcases hx with rfl | ⟨hxlo, hxhi⟩
    · exact Or.inl (by ring)
    · right
      have hprod0 : 0 ≤ s * x := mul_nonneg (by linarith) (by linarith)
      rw [abs_of_nonneg hprod0]
      constructor <;> nlinarith
  · intro p c hp0 hp18 hc
    change F.Safe (p + c)
    right
    rw [abs_of_nonneg (by linarith [hc.1] : 0 ≤ p + c)]
    constructor <;> linarith [hc.1, hc.2]

theorem binary32_minNormal : binary32.minNormal ≤ 1 / 4 := by
  calc
    _ ≤ (2 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num [binary32])
    _ = _ := by norm_num

theorem binary64_minNormal : binary64.minNormal ≤ 1 / 4 := by
  calc
    _ ≤ (2 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num [binary64])
    _ = _ := by norm_num

theorem binary32_threshold : 20 < binary32.overflowThreshold := by
  norm_num [Format.overflowThreshold, binary32]

set_option exponentiation.threshold 1100 in
theorem binary64_threshold : 20 < binary64.overflowThreshold := by
  norm_num [Format.overflowThreshold, binary64]

theorem binary32_box : FP.Adapters.HornerDomain.GuardBox (safeGuards binary32) :=
  guardBox binary32 binary32_minNormal binary32_threshold
theorem binary64_box : FP.Adapters.HornerDomain.GuardBox (safeGuards binary64) :=
  guardBox binary64 binary64_minNormal binary64_threshold


theorem binary32_cap : binary32.unitRoundoff ≤ 1 / 1000 := by
  rw [← formatParameters_unit, binary32_parameters]
  have h := BinaryParameters.binary32.unitRoundoff_le_of_precision (k := 10) (by decide)
  norm_num at h ⊢
  linarith

theorem binary32_domain {x a : ℝ}
    (hx : FP.Adapters.HornerDomain.Argument x) (ha : FP.Adapters.HornerDomain.Coefficient a)
    (cs : List ℝ) (hcs : ∀ c ∈ cs, FP.Adapters.HornerDomain.Coefficient c)
    (hlen : cs.length ≤ 5) :
    Horner.sites (nearestEvenModel binary32) (safeGuards binary32) x a cs ∧
      FP.Adapters.HornerDomain.Invariant cs.length
        (Horner.rounded (nearestEvenModel binary32) x a cs) :=
  FP.Adapters.HornerDomain.domain binary32.unitRoundoff_pos.le binary32_cap
    (nearestEven_relative_contracts binary32) binary32_box hx ha cs hcs hlen


theorem binary64_cap : binary64.unitRoundoff ≤ 1 / 1000 := by
  rw [← formatParameters_unit, binary64_parameters]
  have h := BinaryParameters.binary64.unitRoundoff_le_of_precision (k := 10) (by decide)
  norm_num at h ⊢
  linarith

theorem binary64_domain {x a : ℝ}
    (hx : FP.Adapters.HornerDomain.Argument x) (ha : FP.Adapters.HornerDomain.Coefficient a)
    (cs : List ℝ) (hcs : ∀ c ∈ cs, FP.Adapters.HornerDomain.Coefficient c)
    (hlen : cs.length ≤ 5) :
    Horner.sites (nearestEvenModel binary64) (safeGuards binary64) x a cs ∧
      FP.Adapters.HornerDomain.Invariant cs.length
        (Horner.rounded (nearestEvenModel binary64) x a cs) :=
  FP.Adapters.HornerDomain.domain binary64.unitRoundoff_pos.le binary64_cap
    (nearestEven_relative_contracts binary64) binary64_box hx ha cs hcs hlen

end FP.Range.HornerDomain
