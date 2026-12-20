import FP.Adapters.HornerIEEE
namespace FP.Adapters.HornerIEEETests
open FP.IEEE NumericalAdapters
theorem mixed_empty32 {t a : fp32.Word} {x s : ℝ}
    (ht : fp32.decode? t = some x) (ha : fp32.decode? a = some s) :
    ∃ r, fp32.decode? (Horner.execution (nearestEvenExecution fp32) t a []) = some r ∧
      |r - s| ≤ 0 := by
  simpa [Horner.polynomial, Horner.majorant, Horner.residual, FP.gamma, FP.geomWeight]
    using HornerIEEE.binary32_mixed (cs := []) (bs := []) ht ha (.nil)
      (by trivial) (by simp)

theorem relative_zero64 {t a : fp64.Word} {s : ℝ}
    {cs : List fp64.Word} {bs : List ℝ}
    (ht : fp64.decode? t = some 0) (ha : fp64.decode? a = some s)
    (hc : ListRep fp64.decode? cs bs) (hs : HornerDomain.Coefficient s)
    (hb : ∀ b ∈ bs, HornerDomain.Coefficient b) (hlen : bs.length ≤ 5)
    (hsize : ((2 * bs.length : ℕ) : ℝ) * BinaryParameters.binary64.unitRoundoff < 1) :
    ∃ r, fp64.decode? (Horner.execution (nearestEvenExecution fp64) t a cs) = some r ∧
      |r - Polynomial.eval 0 (Horner.polynomial s bs)| ≤
        FP.gamma BinaryParameters.binary64.unitRoundoff (2 * bs.length) * Horner.majorant 0 s bs :=
  HornerIEEE.binary64_relative_domain ht ha hc (Or.inl rfl) hs hb hlen hsize
end FP.Adapters.HornerIEEETests
