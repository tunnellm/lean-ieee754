import NumericalAdapters.ReportedSchedule
import NumericalAdapters.HornerExecution
import NumericalAdapters.FusedHorner

/-! Horner on raw words. Each schedule asks for precisely the sites it runs.
Only the numerical conclusions require finite input and range certificates. -/
namespace NumericalAdapters.ReportedHorner
open ReportedSchedule HornerAnalysis Providers Profiles

inductive Stage where
  | product | addition | fused
  deriving DecidableEq

variable {W P : Type*} {decode : W → Option ℝ}
    {mp ap : SiteSpec (W × W) W} {fp : SiteSpec (W × W × W) W}
    (mul : { op : ReportedOp (W × W) W P decode // op.Refines mp })
    (add : { op : ReportedOp (W × W) W P decode // op.Refines ap })
    (fma : { op : ReportedOp (W × W × W) W P decode // op.Refines fp })

def separate (t a : W) (cs : List W) : ReportedSchedule Stage W :=
  fold (fun b c => (emit .product mul (b,t)).bind (fun p => emit .addition add (p,c)))
    (ReportedSchedule.pure a) cs

def fused (t a : W) (cs : List W) : ReportedSchedule Stage W :=
  fold (fun b c => emit .fused fma (b,t,c)) (ReportedSchedule.pure a) cs

theorem separate_order (t a : W) (cs : List W) :
    (separate mul add t a cs).log.sites.map FlagEvent.site =
      cs.flatMap (fun _ => [.product, .addition]) := by
  unfold separate
  rw [order _ _ _ [Stage.product, Stage.addition] (fun _ _ => rfl)]
  rfl

theorem fused_order (t a : W) (cs : List W) :
    (fused fma t a cs).log.sites.map FlagEvent.site = cs.map (fun _ => .fused) := by
  unfold fused
  rw [order _ _ _ [.fused] (fun _ _ => rfl)]
  simp only [ReportedSchedule.pure, Logged.pure, List.map_nil, List.nil_append]
  induction cs <;> simp_all

theorem separate_count (t a : W) {cs : List W} {bs : List ℝ} (hc : ListRep decode cs bs) :
    (separate mul add t a cs).log.sites.length = 2 * bs.length := by
  rw [← List.length_map (f := FlagEvent.site), separate_order, ← hc.length_eq]
  clear hc
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ih]; omega

theorem fused_count (t a : W) {cs : List W} {bs : List ℝ} (hc : ListRep decode cs bs) :
    (fused fma t a cs).log.sites.length = bs.length := by
  rw [← List.length_map (f := FlagEvent.site), fused_order, List.length_map, hc.length_eq]

def exec : ScalarExecution W :=
  ⟨decode, fun a b => (add.val.run (a,b)).1, fun a b => (mul.val.run (a,b)).1⟩

theorem separate_word (t a : W) (cs : List W) :
    (separate mul add t a cs).log.value = execution (exec mul add) t a cs := by
  rw [separate, value]
  rfl

variable (pm : mul.val.Profile (PairRep decode)) (pa : add.val.Profile (PairRep decode))
    (pf : fma.val.Profile (TripleRep decode))

theorem fused_word (t a : W) (cs : List W) :
    (fused fma t a cs).log.value = FusedHorner.execution pf.binding.finiteOnly t a cs := by
  rw [fused, value]
  rfl

def model : ScalarModel := ⟨Function.curry pa.model, Function.curry pm.model⟩
def guards : ScalarGuards := ⟨Function.curry pa.guard, Function.curry pm.guard⟩

theorem realizes : RealizesOn (exec mul add) (model mul add pm pa) (guards mul add pm pa) :=
  ⟨fun a b x y h k => pa.realizes (a,b) (x,y) ⟨h,k⟩,
   fun a b x y h k => pm.realizes (a,b) (x,y) ⟨h,k⟩⟩

variable {t a : W} {cs : List W} {x s : ℝ} {bs : List ℝ}
    (ht : decode t = some x) (ha : decode a = some s) (hc : ListRep decode cs bs)
    {u eta etaAdd etaMul : ℝ} (hu : 0 ≤ u)
include ht ha hc hu

theorem separate_bound (initial : FlagSet)
    (he : MixedContracts (model mul add pm pa) (guards mul add pm pa) u etaAdd u etaMul)
    (hg : sites (model mul add pm pa) (guards mul add pm pa) x s bs)
    (size : ((2 * bs.length : ℕ) : ℝ) * u < 1) :
    let run := separate mul add t a cs
    let r := Logged.observe run.log add.val.reader initial
    Reports r.flags (fun e => initial e = true ∨ ∃ i ∈ run.expected, i.2 e) ∧
    ∃ y, r.finiteOnly = some y ∧
      |y - Polynomial.eval x (polynomial s bs)| ≤
        Error.gamma u (2 * bs.length) * majorant x s bs + residual u etaAdd etaMul x bs.length := by
  refine ⟨ReportedSchedule.finish _ _ _, ?_⟩
  rw [Logged.observe_finite, separate_word]
  exact mixed_execution_gamma hu (realizes mul add pm pa) he ht ha hc hg size

theorem fused_bound (initial : FlagSet)
    (he : MixedProfile Spec.fma pf.model pf.guard (fun _ => u) (fun _ => eta))
    (hg : FusedHorner.sites pf.model pf.guard x s bs)
    (size : (bs.length : ℝ) * u < 1) :
    let run := fused fma t a cs
    let r := Logged.observe run.log fma.val.reader initial
    Reports r.flags (fun e => initial e = true ∨ ∃ i ∈ run.expected, i.2 e) ∧
    ∃ y, r.finiteOnly = some y ∧
      |y - Polynomial.eval x (polynomial s bs)| ≤
        Error.gamma u bs.length * majorant x s bs + FusedHorner.residual u eta x bs.length := by
  refine ⟨ReportedSchedule.finish _ _ _, ?_⟩
  rw [Logged.observe_finite, fused_word fma pf]
  exact FusedHorner.mixed_execution_gamma pf.binding.finiteOnly hu he ht ha hc hg size

end NumericalAdapters.ReportedHorner
