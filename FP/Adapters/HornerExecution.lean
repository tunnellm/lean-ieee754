import NumericalAdapters.HornerExecution
import FP.Adapters.Horner
import NumericalAdapters.Representation

/-! Concrete Horner execution transferred to the unchanged abstract proof.
Input decoding, each visited arithmetic guard, and the gamma-size condition are
separate obligations. Multiplication and addition are two rounded operations. -/
noncomputable section
namespace FP.Adapters.Horner
open NumericalAdapters
universe u

def execution {α : Type u} (exec : ScalarExecution α) (t a : α) (cs : List α) : α :=
  cs.foldl (fun r c => exec.mulAdd r t c) a

theorem execution_refines {α : Type u} {exec : ScalarExecution α}
    {m : ScalarModel} {g : ScalarGuards} (hr : RealizesOn exec m g)
    {t a : α} {x s : ℝ} {cs : List α} {bs : List ℝ}
    (ht : exec.decode t = some x) (ha : exec.decode a = some s)
    (hc : ListRep exec.decode cs bs) (hg : sites m g x s bs) :
    exec.decode (execution exec t a cs) = some (rounded m x s bs) :=
  NumericalAdapters.HornerAnalysis.execution_refines hr ht ha hc hg


theorem mixed_execution_gamma {α : Type u} {exec : ScalarExecution α}
    {m : ScalarModel} {g : ScalarGuards} {u etaAdd etaMul : ℝ}
    (hu : 0 ≤ u) (hr : RealizesOn exec m g) (he : MixedContracts m g u etaAdd u etaMul)
    {t a : α} {x s : ℝ} {cs : List α} {bs : List ℝ}
    (ht : exec.decode t = some x) (ha : exec.decode a = some s)
    (hc : ListRep exec.decode cs bs) (hg : sites m g x s bs)
    (hsize : ((2 * bs.length : ℕ) : ℝ) * u < 1) :
    ∃ r, exec.decode (execution exec t a cs) = some r ∧
      |r - Polynomial.eval x (polynomial s bs)| ≤
        FP.gamma u (2 * bs.length) * majorant x s bs +
          residual u etaAdd etaMul x bs.length :=
  NumericalAdapters.HornerAnalysis.mixed_execution_gamma hu hr he ht ha hc hg hsize


theorem relative_execution_gamma {α : Type u} {exec : ScalarExecution α}
    {m : ScalarModel} {g : ScalarGuards} {u : ℝ}
    (hu : 0 ≤ u) (hr : RealizesOn exec m g) (he : RelativeContracts m g u u)
    {t a : α} {x s : ℝ} {cs : List α} {bs : List ℝ}
    (ht : exec.decode t = some x) (ha : exec.decode a = some s)
    (hc : ListRep exec.decode cs bs) (hg : sites m g x s bs)
    (hsize : ((2 * bs.length : ℕ) : ℝ) * u < 1) :
    ∃ r, exec.decode (execution exec t a cs) = some r ∧
      |r - Polynomial.eval x (polynomial s bs)| ≤
        FP.gamma u (2 * bs.length) * majorant x s bs :=
  NumericalAdapters.HornerAnalysis.relative_execution_gamma hu hr he ht ha hc hg hsize



end FP.Adapters.Horner
