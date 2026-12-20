import NumericalAdapters.ReportedOp
import NumericalAdapters.Trajectory

/-! Compose site-specific flag predicates with an ordered raw execution.
A specification can depend on intermediate words, including NaNs. -/
namespace NumericalAdapters

structure ReportedSchedule (ι A : Type*) where
  log : Logged ι A
  expected : List (ι × (Signal → Prop))
  valid : log.ReportsTrace expected

namespace ReportedSchedule
variable {ι A B S W P X : Type*} {decode : W → Option ℝ}

def pure (a : A) : ReportedSchedule ι A := ⟨Logged.pure a, [], .nil⟩

def emit (i : ι) {spec : SiteSpec S W}
    (p : { op : ReportedOp S W P decode // op.Refines spec }) (s : S) :
    ReportedSchedule ι W :=
  ⟨p.val.record i s, [(i, spec.raised s (p.val.run s).1)], p.property.event i s⟩

def bind (r : ReportedSchedule ι A) (k : A → ReportedSchedule ι B) :
    ReportedSchedule ι B :=
  let t := k r.log.value
  ⟨Logged.bind r.log (fun _ => t.log), r.expected ++ t.expected,
    r.valid.bind (k := fun _ => t.log) t.valid⟩

def fold (step : A → X → ReportedSchedule ι A) (init : ReportedSchedule ι A)
    (xs : List X) : ReportedSchedule ι A :=
  xs.foldl (fun r x => r.bind (fun a => step a x)) init

theorem value (step : A → X → ReportedSchedule ι A) (init : ReportedSchedule ι A)
    (xs : List X) : (fold step init xs).log.value =
      xs.foldl (fun a x => (step a x).log.value) init.log.value := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => exact ih (init.bind (fun a => step a x))

theorem order (step : A → X → ReportedSchedule ι A) (init : ReportedSchedule ι A)
    (xs : List X) (stages : List ι)
    (h : ∀ a x, (step a x).log.sites.map FlagEvent.site = stages) :
    (fold step init xs).log.sites.map FlagEvent.site =
      init.log.sites.map FlagEvent.site ++ xs.flatMap (fun _ => stages) := by
  induction xs generalizing init with
  | nil => simp [fold]
  | cons x xs ih =>
    rw [show fold step init (x :: xs) = fold step (init.bind (fun a => step a x)) xs from rfl, ih]
    simp [bind, Logged.bind, SiteComposition.Recorded.andThen, h]

theorem finish (r : ReportedSchedule ι W) (reader : Observation.Reader W P decode)
    (initial : FlagSet) :
    Reports (Logged.observe r.log reader initial).flags
      (fun e => initial e = true ∨ ∃ site ∈ r.expected, site.2 e) :=
  ⟨_, rfl, r.valid.finish initial⟩

end ReportedSchedule
end NumericalAdapters
