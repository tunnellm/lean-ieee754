import NumericalAdapters.Horner
import NumericalAdapters.Representation

/-! Concrete Horner execution transferred to the unchanged abstract proof.
Input decoding, each visited arithmetic guard, and the gamma-size condition are
separate obligations. Multiplication and addition are two rounded operations. -/
noncomputable section
namespace NumericalAdapters.HornerAnalysis
open NumericalAdapters NumericalAdapters.Profiles
universe u

def execution {α : Type u} (exec : ScalarExecution α) (t a : α) (cs : List α) : α :=
  cs.foldl (fun r c => exec.mulAdd r t c) a

theorem execution_refines {α : Type u} {exec : ScalarExecution α}
    {m : ScalarModel} {g : ScalarGuards} (hr : RealizesOn exec m g)
    {t a : α} {x s : ℝ} {cs : List α} {bs : List ℝ}
    (ht : exec.decode t = some x) (ha : exec.decode a = some s)
    (hc : ListRep exec.decode cs bs) (hg : sites m g x s bs) :
    exec.decode (execution exec t a cs) = some (rounded m x s bs) := by
  apply foldl_transfer (rep := fun a s => exec.decode a = some s)
    (inputRep := fun c b => exec.decode c = some b) _ hc ha hg
  intro a s c b has hcb hsite
  exact hr.mulAdd has ht hcb hsite.1 hsite.2

theorem mixed_execution_gamma {α : Type u} {exec : ScalarExecution α}
    {m : ScalarModel} {g : ScalarGuards} {u etaAdd etaMul : ℝ}
    (hu : 0 ≤ u) (hr : RealizesOn exec m g) (he : MixedContracts m g u etaAdd u etaMul)
    {t a : α} {x s : ℝ} {cs : List α} {bs : List ℝ}
    (ht : exec.decode t = some x) (ha : exec.decode a = some s)
    (hc : ListRep exec.decode cs bs) (hg : sites m g x s bs)
    (hsize : ((2 * bs.length : ℕ) : ℝ) * u < 1) :
    ∃ r, exec.decode (execution exec t a cs) = some r ∧
      |r - Polynomial.eval x (polynomial s bs)| ≤
        NumericalAdapters.Error.gamma u (2 * bs.length) * majorant x s bs +
          residual u etaAdd etaMul x bs.length :=
  ⟨rounded m x s bs, execution_refines hr ht ha hc hg,
    mixed_polynomial_gamma hu he x s bs hg hsize⟩

theorem relative_execution_gamma {α : Type u} {exec : ScalarExecution α}
    {m : ScalarModel} {g : ScalarGuards} {u : ℝ}
    (hu : 0 ≤ u) (hr : RealizesOn exec m g) (he : RelativeContracts m g u u)
    {t a : α} {x s : ℝ} {cs : List α} {bs : List ℝ}
    (ht : exec.decode t = some x) (ha : exec.decode a = some s)
    (hc : ListRep exec.decode cs bs) (hg : sites m g x s bs)
    (hsize : ((2 * bs.length : ℕ) : ℝ) * u < 1) :
    ∃ r, exec.decode (execution exec t a cs) = some r ∧
      |r - Polynomial.eval x (polynomial s bs)| ≤
        NumericalAdapters.Error.gamma u (2 * bs.length) * majorant x s bs := by
  refine ⟨rounded m x s bs, execution_refines hr ht ha hc hg, ?_⟩
  rw [polynomial_eval]
  exact relative_gamma_bound hu he x s bs hg hsize

end NumericalAdapters.HornerAnalysis
