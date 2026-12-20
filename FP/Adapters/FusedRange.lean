import FP.Adapters.Bindings
import FP.Range.Interval
import NumericalAdapters.FusedRange

/-! Interval certification for nearest-even software FMA in any valid
interchange format. The parameters come from the same format as the words. -/
namespace FP.Adapters.FusedHorner
open FP.IEEE FP.Range NumericalAdapters FPBackend.Bindings HornerAnalysis

/-- The checker handles every intermediate guard. Only input enclosures
and the gamma condition remain with the caller. -/
theorem checked_execution_gamma (I : Interchange) [I.Valid] {t a : I.Word} {cs : List I.Word} {x s : ℝ} {bs : List ℝ}
    {X S J : Interval} {coeffs : List Interval}
    (ht : I.decode? t = some x) (ha : I.decode? a = some s)
    (hc : ListRep I.decode? cs bs)
    (hx : X.Contains x) (hs : S.Contains s)
    (hb : List.Forall₂ Interval.Contains coeffs bs)
    (check : FusedRange.checkFold (.ofFormat I.format) X S coeffs = some J)
    (hsize : (bs.length : ℝ) * I.format.unitRoundoff < 1) :
    ∃ r, I.decode? (NumericalAdapters.FusedHorner.execution (fma I) t a cs) = some r ∧ J.Contains r ∧
      |r - Polynomial.eval x (polynomial s bs)| ≤
        Error.gamma I.format.unitRoundoff bs.length * majorant x s bs +
          NumericalAdapters.FusedHorner.residual I.format.unitRoundoff (I.format.minSubnormal / 2)
            x bs.length := by
  have law := FusedRange.checked_execution_gamma (fma I) (p := .ofFormat I.format)
    (by unfold Params.ofFormat; positivity)
    (by simpa only [Params.ofFormat_u, Params.ofFormat_ε] using fma_mixed I)
    (fun i hi => by rw [Params.ofFormat_threshold] at hi; exact hi)
    ht ha hc hx hs hb check (by simpa only [Params.ofFormat_u] using hsize)
  simpa only [Params.ofFormat_u, Params.ofFormat_ε] using law

end FP.Adapters.FusedHorner
