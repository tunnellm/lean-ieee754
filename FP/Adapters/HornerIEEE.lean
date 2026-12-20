import FP.Adapters.HornerExecution
import FP.Range.HornerDomain

/-! Nearest-even binary32/64 Horner consumers. Mixed-error bounds permit
underflow when all upper-range site guards hold. Relative bounds use the
separate lower/upper domain invariant; neither theorem changes the schedule. -/
noncomputable section
namespace FP.Adapters.HornerIEEE
open NumericalAdapters FP.IEEE

theorem binary32_mixed {t a : fp32.Word} {x s : ℝ}
    {cs : List fp32.Word} {bs : List ℝ}
    (ht : fp32.decode? t = some x) (ha : fp32.decode? a = some s)
    (hc : ListRep fp32.decode? cs bs)
    (hg : Horner.sites (nearestEvenModel IEEE.binary32) (noOverflowGuards IEEE.binary32) x s bs)
    (hsize : ((2 * bs.length : ℕ) : ℝ) * BinaryParameters.binary32.unitRoundoff < 1) :
    ∃ r, fp32.decode? (Horner.execution (nearestEvenExecution fp32) t a cs) = some r ∧
      |r - Polynomial.eval x (Horner.polynomial s bs)| ≤
        FP.gamma BinaryParameters.binary32.unitRoundoff (2 * bs.length) * Horner.majorant x s bs +
          Horner.residual BinaryParameters.binary32.unitRoundoff
            (BinaryParameters.binary32.minSubnormal / 2)
            (BinaryParameters.binary32.minSubnormal / 2) x bs.length :=
  Horner.mixed_execution_gamma BinaryParameters.binary32.unitRoundoff_pos.le
    (nearestEven_realizes fp32) binary32_parameterized_mixed ht ha hc hg hsize

theorem binary32_relative_domain {t a : fp32.Word} {x s : ℝ}
    {cs : List fp32.Word} {bs : List ℝ}
    (ht : fp32.decode? t = some x) (ha : fp32.decode? a = some s)
    (hc : ListRep fp32.decode? cs bs)
    (hx : HornerDomain.Argument x) (hs : HornerDomain.Coefficient s)
    (hb : ∀ b ∈ bs, HornerDomain.Coefficient b) (hlen : bs.length ≤ 5)
    (hsize : ((2 * bs.length : ℕ) : ℝ) * BinaryParameters.binary32.unitRoundoff < 1) :
    ∃ r, fp32.decode? (Horner.execution (nearestEvenExecution fp32) t a cs) = some r ∧
      |r - Polynomial.eval x (Horner.polynomial s bs)| ≤
        FP.gamma BinaryParameters.binary32.unitRoundoff (2 * bs.length) * Horner.majorant x s bs :=
  Horner.relative_execution_gamma BinaryParameters.binary32.unitRoundoff_pos.le
    (nearestEven_relative_realizes fp32) binary32_parameterized_relative ht ha hc
    (FP.Range.HornerDomain.binary32_domain hx hs bs hb hlen).1 hsize

theorem binary64_mixed {t a : fp64.Word} {x s : ℝ}
    {cs : List fp64.Word} {bs : List ℝ}
    (ht : fp64.decode? t = some x) (ha : fp64.decode? a = some s)
    (hc : ListRep fp64.decode? cs bs)
    (hg : Horner.sites (nearestEvenModel IEEE.binary64) (noOverflowGuards IEEE.binary64) x s bs)
    (hsize : ((2 * bs.length : ℕ) : ℝ) * BinaryParameters.binary64.unitRoundoff < 1) :
    ∃ r, fp64.decode? (Horner.execution (nearestEvenExecution fp64) t a cs) = some r ∧
      |r - Polynomial.eval x (Horner.polynomial s bs)| ≤
        FP.gamma BinaryParameters.binary64.unitRoundoff (2 * bs.length) * Horner.majorant x s bs +
          Horner.residual BinaryParameters.binary64.unitRoundoff
            (BinaryParameters.binary64.minSubnormal / 2)
            (BinaryParameters.binary64.minSubnormal / 2) x bs.length :=
  Horner.mixed_execution_gamma BinaryParameters.binary64.unitRoundoff_pos.le
    (nearestEven_realizes fp64) binary64_parameterized_mixed ht ha hc hg hsize

theorem binary64_relative_domain {t a : fp64.Word} {x s : ℝ}
    {cs : List fp64.Word} {bs : List ℝ}
    (ht : fp64.decode? t = some x) (ha : fp64.decode? a = some s)
    (hc : ListRep fp64.decode? cs bs)
    (hx : HornerDomain.Argument x) (hs : HornerDomain.Coefficient s)
    (hb : ∀ b ∈ bs, HornerDomain.Coefficient b) (hlen : bs.length ≤ 5)
    (hsize : ((2 * bs.length : ℕ) : ℝ) * BinaryParameters.binary64.unitRoundoff < 1) :
    ∃ r, fp64.decode? (Horner.execution (nearestEvenExecution fp64) t a cs) = some r ∧
      |r - Polynomial.eval x (Horner.polynomial s bs)| ≤
        FP.gamma BinaryParameters.binary64.unitRoundoff (2 * bs.length) * Horner.majorant x s bs :=
  Horner.relative_execution_gamma BinaryParameters.binary64.unitRoundoff_pos.le
    (nearestEven_relative_realizes fp64) binary64_parameterized_relative ht ha hc
    (FP.Range.HornerDomain.binary64_domain hx hs bs hb hlen).1 hsize

end FP.Adapters.HornerIEEE
