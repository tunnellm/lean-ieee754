import NumericalAdapters.ReportedSchedule
import NumericalAdapters.MixedSum

/-! Widen each source, round each accumulator update, then narrow the
computed accumulator. The final event is present even for an empty list. -/
namespace NumericalAdapters.ReportedMixed
open ReportedSchedule Providers Profiles

inductive Stage where
  | widen | add | narrow
  deriving DecidableEq

variable {A B C P Q : Type*} {da : A → Option ℝ} {db : B → Option ℝ} {dc : C → Option ℝ}
    {wi : SiteSpec A B} {ad : SiteSpec (B × B) B} {na : SiteSpec B C}
    (wide : { op : ReportedOp A B P db // op.Refines wi })
    (add : { op : ReportedOp (B × B) B P db // op.Refines ad })
    (out : { op : ReportedOp B C Q dc // op.Refines na })

def accumulate (seed : B) (xs : List A) : ReportedSchedule Stage B :=
  fold (fun s x => (emit .widen wide x).bind (fun y => emit .add add (s,y)))
    (ReportedSchedule.pure seed) xs

def run (seed : B) (xs : List A) : ReportedSchedule Stage C :=
  (accumulate wide add seed xs).bind (emit .narrow out)

theorem order (seed : B) (xs : List A) :
    (run wide add out seed xs).log.sites.map FlagEvent.site =
      xs.flatMap (fun _ => [.widen,.add]) ++ [.narrow] := by
  have h : (accumulate wide add seed xs).log.sites.map FlagEvent.site =
      xs.flatMap (fun _ => [.widen,.add]) := by
    unfold accumulate
    rw [ReportedSchedule.order _ _ _ [Stage.widen,.add] (fun _ _ => rfl)]
    rfl
  simp only [run, ReportedSchedule.bind, Logged.bind, SiteComposition.Recorded.andThen,
    List.map_append, h]
  rfl

/-- Zero local error and no exceptions on any finite source. Exceptional
sources still use the full site relation and are included in the log. -/
def ExactWidening (source : A → Option ℝ) (op : ReportedOp A B P db) : Prop :=
  ∀ a x, source a = some x → db (op.run a).1 = some x ∧ (op.run a).2 = FlagSet.clear

variable (hw : ExactWidening da wide.val)
    (pa : add.val.Profile (PairRep db)) (po : out.val.Profile (ScalarRep db))

def input (h : ExactWidening da wide.val) : Providers.Cast da db where
  run a := (wide.val.run a).1
  model := id
  guard _ := True
  realizes a x ha _ := (h a x ha).1

theorem raw (seed : B) (xs : List A) (hw : ExactWidening da wide.val)
    (pa : add.val.Profile (PairRep db)) (po : out.val.Profile (ScalarRep db)) :
    (run wide add out seed xs).log.value =
      po.binding.finiteOnly.run (MixedSum.accumulate (input wide hw) pa.binding.finiteOnly seed xs) := by
  change (out.val.run (accumulate wide add seed xs).log.value).1 = _
  rw [accumulate, value]
  rfl

include hw pa po in
theorem bound {v f u e : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u)
    (ha : MixedProfile Spec.add pa.model pa.guard (fun _ => v) (fun _ => f))
    (ho : MixedProfile id po.model po.guard (fun _ => u) (fun _ => e))
    {seed : B} {xs : List A} {ys : List ℝ}
    (hz : db seed = some 0) (hx : ListRep da xs ys)
    (hg : FoldGuards (MixedSum.step (input wide hw) pa.binding.finiteOnly)
      (MixedSum.site (input wide hw) pa.binding.finiteOnly) 0 ys)
    (go : po.guard (ys.foldl (MixedSum.step (input wide hw) pa.binding.finiteOnly) 0))
    (initial : FlagSet) :
    let r := run wide add out seed xs
    let o := Logged.observe r.log out.val.reader initial
    Reports o.flags (fun e => initial e = true ∨ ∃ i ∈ r.expected, i.2 e) ∧
    (∃ y, db (accumulate wide add seed xs).log.value = some y ∧ po.guard y) ∧
    ∃ z, o.finiteOnly = some z ∧
      Error.MixedError u ((1+u)*MixedSum.budget 0 0 v f 0 0 ys + e) ys.sum z := by
  refine ⟨ReportedSchedule.finish _ _ _, ?_, ?_⟩
  · have ht := MixedSum.transfer (input wide hw) pa.binding.finiteOnly hz hx hg
    rw [accumulate, value]
    exact ⟨_, ht, go⟩
  · rw [Logged.observe_finite, raw wide add out seed xs hw pa po]
    exact MixedSum.mixed (input wide hw) pa.binding.finiteOnly po.binding.finiteOnly
      ⟨fun x _ => by simp [input, Error.MixedError]⟩ ha hv hu ho hz hx hg go

end NumericalAdapters.ReportedMixed
