import NumericalAdapters.ObservationLaws
import NumericalAdapters.FlagLaws
import NumericalAdapters.Equivalence
import NumericalAdapters.ModeSelection
import NumericalAdapters.RichProviders

/-! A full-report operation is sufficient for recording a schedule. Its raw
contract, representation laws and numerical model are separate evidence. -/
namespace NumericalAdapters

/-- Independent reference information for a raw word. -/
structure WordSpec (W P : Type*) where
  category : W → Observation.Class
  negative : W → Bool
  kind : W → Option Bool
  payload : W → Option P
  value : W → ℝ

structure Observation.Reader.Conforms {W P : Type*} {decode : W → Option ℝ}
    (reader : Observation.Reader W P decode) (spec : WordSpec W P) : Prop where
  classifies : Observation.Classifies reader.read spec.category
  sign : Observation.SignAgrees reader.read spec.negative
  kind : Observation.NaNKindAgrees reader.read spec.kind
  payload : Observation.NaNPayloadAgrees reader.read spec.payload
  finite : Observation.FiniteValuesAgree reader.read spec.category spec.value

/-- The word and the complete local report come from one execution. -/
structure ReportedOp (S W P : Type*) (decode : W → Option ℝ) where
  run : S → W × FlagSet
  reader : Observation.Reader W P decode

/-- A relation allows a supplier to specify a permitted set of words.
Reference exception predicates can inspect the delivered word. -/
structure SiteSpec (S W : Type*) where
  result : S → W → Prop
  raised : S → W → Signal → Prop

namespace ReportedOp
variable {S W P A V Q ι : Type*} {decode : W → Option ℝ} {out : V → Option ℝ}

def rich (op : ReportedOp S W P decode) : RichOp S W P decode :=
  ⟨fun s => let r := op.run s; (r.1, some r.2), op.reader⟩

def record (op : ReportedOp S W P decode) (i : ι) (s : S) : Logged ι W :=
  let r := op.run s
  Logged.emit i r.1 r.2

theorem observed (op : ReportedOp S W P decode) (i : ι) (s : S) :
    Logged.observe (op.record i s) op.reader = op.rich.apply s := by
  have he : Logged.finish FlagSet.clear (op.record i s) = (op.run s).2 := by
    funext e
    simp [Logged.finish, Logged.flags, record, Logged.emit, FlagSet.union, FlagSet.clear]
  simp only [Logged.observe, he]
  rfl

theorem projection (op : ReportedOp S W P decode) (i : ι) (s : S) (initial : FlagSet) :
    (Logged.observe (op.record i s) op.reader initial).finiteOnly = op.rich.finiteOnly s := rfl

structure Refines (op : ReportedOp S W P decode) (spec : SiteSpec S W) : Prop where
  word : ∀ s, spec.result s (op.run s).1
  flags : ∀ s e, (op.run s).2 e = true ↔ spec.raised s (op.run s).1 e

variable {op : ReportedOp S W P decode} {spec : SiteSpec S W}

theorem Refines.reports (h : op.Refines spec) :
    op.rich.ReportsOn (fun _ => True) (fun s => spec.raised s (op.run s).1) :=
  fun s _ => ⟨_, rfl, h.flags s⟩

theorem Refines.event (h : op.Refines spec) (i : ι) (s : S) :
    Logged.ReportsTrace (op.record i s) [(i, spec.raised s (op.run s).1)] :=
  Logged.ReportsTrace.emit i _ (h.reports s trivial)

/-- Composition retains the intermediate word for the continuation and
both exception conditions for the sticky result. -/
theorem Refines.chain (h : op.Refines spec) {next : ReportedOp W V Q out}
    {other : SiteSpec W V} (k : next.Refines other) (s : S) :
    let x := (op.run s).1
    let r := next.rich.resume (op.rich.apply s)
    spec.result s x ∧ other.result x r.word ∧
      Reports r.flags (fun e => spec.raised s x e ∨ other.raised x r.word e) :=
  ⟨h.word s, k.word _, (h.reports s trivial).combine (k.reports _ trivial)⟩

/-- Attach a numerical profile only where a guarded proof is available. -/
structure Profile (op : ReportedOp S W P decode) (rep : S → A → Prop) where
  model : A → ℝ
  guard : A → Prop
  realizes : ∀ s x, rep s x → guard x → decode (op.run s).1 = some (model x)

variable {rep : S → A → Prop}

def Profile.binding (p : op.Profile rep) : Providers.RichBinding rep decode P where
  operation := op.rich
  model := p.model
  guard := p.guard
  realizes s x hr hg := (op.rich.projection s).trans (p.realizes s x hr hg)

theorem Profile.same_execution (p : op.Profile rep) (s : S) :
    p.binding.finiteOnly.run s = (op.run s).1 ∧ p.binding.apply s = op.rich.apply s :=
  ⟨rfl,rfl⟩

theorem Profile.transfer (p : op.Profile rep) {target : A → ℝ} {domain : A → Prop}
    {error : A → ℝ → ℝ → Prop} (law : OperationErrorOn target p.model domain error)
    {s : S} {x : A} (hr : rep s x) (hg : p.guard x) (hd : domain x) :
    ∃ y, (op.rich.apply s).finiteOnly = some y ∧ error x (target x) y :=
  p.binding.transfer law hr hg hd

/-- A mode-indexed contract prevents switching the execution while
retaining another mode's proof. -/
abbrev Supplier (S W P : Type*) (decode : W → Option ℝ) (spec : Mode → SiteSpec S W) :=
  ModeProvider (fun m => { p : ReportedOp S W P decode // p.Refines (spec m) })

variable {rules : Mode → SiteSpec S W}

theorem selected (provider : Supplier S W P decode rules) (plan : ModePlan ι)
    (h : ∀ i, provider.supports (plan i)) (i : ι) (s : S) :
    let p := (provider.select plan h i).val
    (rules (plan i)).result s (p.run s).1 ∧
      Logged.ReportsTrace (p.record i s) [(i, (rules (plan i)).raised s (p.run s).1)] :=
  ⟨(provider.select plan h i).property.word s, (provider.select plan h i).property.event i s⟩

theorem unsupported (provider : Supplier S W P decode rules) (m : Mode) :
    provider.lookup m = none ↔ ¬provider.supports m := provider.lookup_none m

/-- Consume a single selected execution as both a numerical bound and a
precise sticky flag theorem. The profile is indexed by the selected operation,
so a mode override changes the proof obligation at that site. -/
theorem selected_transfer (provider : Supplier S W P decode rules) (plan : ModePlan ι)
    (h : ∀ i, provider.supports (plan i)) (i : ι) (initial : FlagSet)
    (p : (provider.select plan h i).val.Profile rep)
    {target : A → ℝ} {domain : A → Prop} {error : A → ℝ → ℝ → Prop}
    (law : OperationErrorOn target p.model domain error)
    {s : S} {x : A} (hr : rep s x) (hg : p.guard x) (hd : domain x) :
    let chosen := (provider.select plan h i).val
    let r := Logged.observe (chosen.record i s) chosen.reader initial
    (rules (plan i)).result s r.word ∧
      Reports r.flags (fun e => initial e = true ∨ (rules (plan i)).raised s r.word e) ∧
      ∃ y, r.finiteOnly = some y ∧ error x (target x) y := by
  obtain ⟨hw, trace⟩ := selected provider plan h i s
  refine ⟨hw, ⟨_, rfl, ?_⟩, p.transfer law hr hg hd⟩
  intro e
  simpa only [List.mem_singleton, exists_eq_left] using! trace.finish initial e

theorem same_flags {other : ReportedOp S V Q out} {spec' : SiteSpec S V}
    (h : op.Refines spec) (k : other.Refines spec') (s : S)
    (common : ∀ e, spec.raised s (op.run s).1 e ↔ spec'.raised s (other.run s).1 e) :
    Outcome.SameFlags (op.rich.apply s) (other.rich.apply s) := by
  have he : (op.run s).2 = (other.run s).2 := by
    funext e
    exact Bool.eq_iff_iff.mpr ((h.flags s e).trans ((common e).trans (k.flags s e).symm))
  exact ⟨_, rfl, congrArg some he.symm⟩

theorem numerical (other : ReportedOp S V Q out) (s : S) :
    Outcome.Numerical (op.rich.apply s) (other.rich.apply s) ↔
      ∃ x, decode (op.run s).1 = some x ∧ out (other.run s).1 = some x := by
  change (∃ x, op.rich.finiteOnly s = some x ∧ other.rich.finiteOnly s = some x) ↔ _
  simp only [RichOp.projection]
  rfl

theorem bitwise {B : Type*} (other : ReportedOp S V Q out) (s : S)
    {left : Observation.Encoding W B} {right : Observation.Encoding V B}
    {u : W → B} {v : V → B} (hl : left.Agrees u) (hr : right.Agrees v) :
    Outcome.Bitwise left right (op.rich.apply s) (other.rich.apply s) ↔
      u (op.run s).1 = v (other.run s).1 := by
  unfold Outcome.Bitwise
  rw [hl _, hr _]
  rfl
end ReportedOp
end NumericalAdapters
