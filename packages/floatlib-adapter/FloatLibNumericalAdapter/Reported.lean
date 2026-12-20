import FloatLibNumericalAdapter.Status
import FloatLibNumericalAdapter.Bindings

/-! Four-mode word and status supplier for the independent FloatLib backend.
Numerical profiles reuse the guarded nearest-even bindings. -/
namespace NumericalAdapters.FloatLibBackend.Rich
open FloatLib.Floats.Formats.BinaryInterchange
open Model

def direction : FourMode → IEEERoundingMode
  | .nearestEven => .nearestEven
  | .towardZero => .towardZero
  | .towardNegative => .towardNegativeInfinity
  | .towardPositive => .towardPositiveInfinity

theorem direction_bijective : Function.Bijective direction := by
  constructor
  · intro a b h
    cases a <;> cases b <;> simp_all [direction]
  · intro m
    cases m
    · exact ⟨.nearestEven,rfl⟩
    · exact ⟨.towardZero,rfl⟩
    · exact ⟨.towardPositive,rfl⟩
    · exact ⟨.towardNegative,rfl⟩

structure Family (S : Type) (F : FloatFormat) where
  execute : IEEERoundingMode → S → IEEEOutcome F
  value : IEEERoundingMode → S → Model F
  flags : IEEERoundingMode → S → Model F → IEEEStatus
  word : ∀ m s, (execute m s).value = value m s
  status : ∀ m s, (execute m s).status = flags m s (value m s)

variable {S : Type} {F : FloatFormat}
namespace Family
variable (f : Family S F)

def run (m : FourMode) (s : S) : Model F × FlagSet :=
  let r := f.execute (direction m) s
  (r.value, report r.status)

def rules (m : Mode) : SiteSpec S (Model F) where
  result s w := ∃ k, m.legacy? = some k ∧ w = f.value (direction k) s
  raised s w e := ∃ k, m.legacy? = some k ∧
    (f.flags (direction k) s w).isSet (flag e) = true

noncomputable def op (m : FourMode) : ReportedOp S (Model F) ℕ (finiteDecode F) :=
  ⟨f.run m, reader F⟩

theorem refines {m : Mode} {k : FourMode} (h : m.legacy? = some k) :
    (f.op k).Refines (f.rules m) := by
  constructor
  · exact fun s => ⟨k,h,f.word _ s⟩
  · intro s e
    simp only [op, run, report, rules, h, Option.some.injEq, f.status, f.word]
    exact ⟨fun he => ⟨k,rfl,he⟩, fun ⟨_,rfl,he⟩ => he⟩

noncomputable def supplier :
    ReportedOp.Supplier S (Model F) ℕ (finiteDecode F) f.rules where
  supports m := m.legacy?.isSome
  available _ := inferInstance
  supply m h := ⟨f.op (m.legacy?.get h), f.refines (Option.some_get h).symm⟩

theorem unsupported (m : Mode) : f.supplier.lookup m = none ↔ m = .nearestAway := by
  rw [f.supplier.lookup_none]
  change (¬ m.legacy?.isSome = true) ↔ _
  cases m <;> decide

theorem projection (k : FourMode) (s : S) :
    (f.op k).rich.finiteOnly s = finiteDecode F (f.value (direction k) s) :=
  ((f.op k).rich.projection s).trans (congrArg (finiteDecode F) (f.word _ s))

theorem selected {ι : Type*} (plan : ModePlan ι)
    (supported : ∀ i, f.supplier.supports (plan i)) (i : ι) (s : S) :
    let k := (plan i).legacy?.get (supported i)
    let op := (f.supplier.select plan supported i).val
    (op.run s).1 = f.value (direction k) s ∧
    (op.run s).2 = report (f.flags (direction k) s (op.run s).1) ∧
    op.rich.finiteOnly s = finiteDecode F (f.value (direction k) s) ∧
    op.reader.Conforms (words F) := by
  let k := (plan i).legacy?.get (supported i)
  refine ⟨f.word _ s, ?_, f.projection k s, conforms F⟩
  change report (f.execute (direction k) s).status = report (f.flags _ s (f.execute _ s).value)
  rw [f.word, f.status]

noncomputable def profile {A : Type} {rep : S → A → Prop}
    (p : Providers.Binding rep (finiteDecode F))
    (same : ∀ s, f.value .nearestEven s = p.run s) :
    (f.op .nearestEven).Profile rep where
  model := p.model
  guard := p.guard
  realizes s a hr hg := by
    change finiteDecode F (f.execute .nearestEven s).value = _
    rw [f.word, same]
    exact p.realizes s a hr hg

end Family

def binary (F : FloatFormat) : BinaryOp → Family (Model F × Model F) F
  | .add => ⟨fun m p => addWithStatus p.1 p.2 m,
      fun m p => addWithRounding m p.1 p.2, fun m p => sumFlags m p.1 p.2,
      fun m _ => addWithStatus_value _ _ m, fun m p => sum_flags m p.1 p.2⟩
  | .sub => ⟨fun m p => subWithStatus p.1 p.2 m,
      fun m p => subWithRounding m p.1 p.2, fun m p => sumFlags m p.1 (neg p.2),
      fun m _ => subWithStatus_value _ _ m, fun m p => sum_flags m p.1 (neg p.2)⟩
  | .mul => ⟨fun m p => mulWithStatus p.1 p.2 m,
      fun m p => mulWithRounding m p.1 p.2, fun m p => productFlags m p.1 p.2,
      fun m _ => mulWithStatus_value _ _ m, fun m p => product_flags m p.1 p.2⟩
  | .div => ⟨fun m p => divWithStatus p.1 p.2 m,
      fun m p => divWithRounding m p.1 p.2, fun m p => quotientFlags m p.1 p.2,
      fun m _ => divWithStatus_value _ _ m, fun m p => quotient_flags m p.1 p.2⟩

def sqrt (F : FloatFormat) : Family (Model F) F :=
  ⟨fun m x => sqrtWithStatus x m, sqrtWithRounding, rootFlags,
    fun m x => sqrtWithStatus_value x m, root_flags⟩

def fma (F : FloatFormat) : Family (Model F × Model F × Model F) F :=
  ⟨fun m p => fmaWithStatus p.1 p.2.1 p.2.2 m,
   fun m p => fmaWithRounding m p.1 p.2.1 p.2.2, fun m p => fusedFlags m p.1 p.2.1 p.2.2,
   fun m _ => fmaWithStatus_value _ _ _ m, fun m p => fused_flags m p.1 p.2.1 p.2.2⟩

def convert (S D : FloatFormat) : Family (Model S) D :=
  ⟨fun m x => castWithStatus S D x m, fun m x => castWithRounding S D x m, castFlags,
    fun m x => castWithStatus_value S D x m, cast_flags⟩

noncomputable section
variable (F : FloatFormat) (h : F.isIEEE = true)

def binaryProfile (b : BinaryOp) :=
  (binary F b).profile (Bindings.binary F h b) (by
    rintro ⟨x,y⟩
    cases b <;> try rfl
    change Model.add x (neg y) = Model.sub x y
    rw [Proof.add_eq_spec, Proof.sub_eq_spec]
    rfl)

def sqrtProfile := (sqrt F).profile (Bindings.sqrt F h) (fun _ => rfl)
def fmaProfile := (fma F).profile (Bindings.fma F h) (fun _ => rfl)
def castProfile (S : FloatFormat) :=
  (convert S F).profile (Bindings.convert S F h) (fun _ => rfl)

end
end NumericalAdapters.FloatLibBackend.Rich
