import NumericalAdapters.Trajectory
import FP.Adapters.SelectedRange

namespace FP.Adapters.Selected.Horner
open FP.IEEE FP.Range NumericalAdapters ModeProfile HornerAnalysis
noncomputable section

def model (F : Format) (m : Mode) : ScalarModel :=
  ⟨fun x y => ModeProfile.round F m (x+y), fun x y => ModeProfile.round F m (x*y)⟩

def guard (F : Format) (m : Mode) : ScalarGuards :=
  ⟨fun x y => InRange F m (x+y), fun x y => InRange F m (x*y)⟩

def checkSeparate (F : Format) (m : Mode) (X S : Interval) (cs : List Interval) :=
  Range.checkFold (fun A C => checkAffine (params F m) A X C) S cs

theorem sound (F : Format) (m : Mode) {X S J : Interval} {x s : ℝ}
    {cs : List Interval} {ys : List ℝ} (hx : X.Contains x) (hs : S.Contains s)
    (hy : List.Forall₂ Interval.Contains cs ys)
    (h : checkSeparate F m X S cs = some J) :
    sites (model F m) (guard F m) x s ys ∧ J.Contains (rounded (model F m) x s ys) := by
  induction hy generalizing S s with
  | nil =>
    have he : S = J := Option.some.inj h
    exact ⟨trivial, he ▸ hs⟩
  | @cons C c cs ys hc _ ih =>
    cases hp : checkRound (params F m) (S.mul X) with
    | none => simp [checkSeparate, Range.checkFold, checkAffine, hp] at h
    | some P =>
      cases ha : checkRound (params F m) (P.add C) with
      | none => simp [checkSeparate, Range.checkFold, checkAffine, hp, ha] at h
      | some A =>
        have hn : checkSeparate F m X A cs = some J := by
          simpa [checkSeparate, Range.checkFold, checkAffine, hp, ha] using h
        obtain ⟨gp,hp'⟩ := check F m (Interval.contains_mul hs hx) hp
        obtain ⟨ga,ha'⟩ := check F m (Interval.contains_add hp' hc) ha
        obtain ⟨gs,out⟩ := ih ha' hn
        exact ⟨⟨⟨gp,ga⟩,gs⟩,out⟩

inductive Stage where
  | product | addition | fused

variable (I : Interchange) [I.Valid] (m : Mode)

def exec : ScalarExecution I.Word :=
  ⟨I.decode?, fun s c => ((add I m).run (s,c)).value, fun s t => ((mul I m).run (s,t)).value⟩

theorem realizes : RealizesOn (exec I m) (model I.format m) (guard I.format m) :=
  ⟨fun a b x y h k g => (add I m).finite (a,b) (x,y) ⟨h,k⟩ trivial g,
   fun a b x y h k g => (mul I m).finite (a,b) (x,y) ⟨h,k⟩ trivial g⟩

def log (fused : Bool) (t a : I.Word) (cs : List I.Word) : Logged Stage I.Word :=
  Logged.fold (fun s c => if fused then
      EventLog.record .fused ((fma I m).run (s,t,c))
    else Logged.bind (EventLog.record .product ((mul I m).run (s,t)))
      (fun p => EventLog.record .addition ((add I m).run (p,c)))) (Logged.pure a) cs

def result (fused : Bool) (t a : I.Word) (cs : List I.Word) :=
  Logged.observe (log I m fused t a cs) (RichIEEE.reader I)

theorem flags (fused : Bool) (t a : I.Word) (cs : List I.Word) (f : Signal) :
    (result I m fused t a cs).flags.map (· f) = some true ↔
      ∃ e ∈ (log I m fused t a cs).sites, e.raised f = true := by
  change some (Logged.finish FlagSet.clear _ f) = some true ↔ _
  simp [Logged.finish_iff, FlagSet.clear]

variable {t a : I.Word} {cs : List I.Word} {x s : ℝ} {ys : List ℝ}
    {X S J : Interval} {bounds : List Interval}
    (ht : I.decode? t = some x) (ha : I.decode? a = some s) (hc : ListRep I.decode? cs ys)
    (hx : X.Contains x) (hs : S.Contains s) (hy : List.Forall₂ Interval.Contains bounds ys)
include ht ha hc hx hs hy

theorem separate_bound (checked : checkSeparate I.format m X S bounds = some J)
    (size : ((2 * ys.length : ℕ) : ℝ) * u I.format m < 1) :
    ∃ r, (result I m false t a cs).finiteOnly = some r ∧
      |r - Polynomial.eval x (polynomial s ys)| ≤
        Error.gamma (u I.format m) (2 * ys.length) * majorant x s ys +
          residual (u I.format m) (eta I.format m) (eta I.format m) x ys.length := by
  have hg := (sound _ _ hx hs hy checked).1
  have he : MixedContracts (model I.format m) (guard I.format m)
      (u I.format m) (eta I.format m) (u I.format m) (eta I.format m) :=
    ⟨fun a b _ => ModeProfile.mixed _ _ (a+b), fun a b _ => ModeProfile.mixed _ _ (a*b)⟩
  rw [result, Logged.observe_finite, log, Logged.fold_value]
  exact mixed_execution_gamma (u_pos _ _).le (realizes I m) he ht ha hc hg size

theorem fused_bound (checked : FusedRange.checkFold (params I.format m) X S bounds = some J)
    (size : (ys.length : ℝ) * u I.format m < 1) :
    ∃ r, (result I m true t a cs).finiteOnly = some r ∧ J.Contains r ∧
      |r - Polynomial.eval x (polynomial s ys)| ≤
        Error.gamma (u I.format m) ys.length * majorant x s ys +
          NumericalAdapters.FusedHorner.residual (u I.format m) (eta I.format m) x ys.length := by
  have law := FusedRange.checked_execution_gamma (fma I m).rich.finiteOnly
    (nonneg I.format m) (by
      constructor
      intro i _
      rw [cast_u, cast_eta]
      exact ModeProfile.mixed _ _ (Providers.Spec.fma i))
    (fun _ h => ⟨trivial, cover I.format m h⟩) ht ha hc hx hs hy checked (by simpa using size)
  rw [result, Logged.observe_finite, log, Logged.fold_value]
  simp only [cast_u, cast_eta] at law
  exact law

end
end FP.Adapters.Selected.Horner
