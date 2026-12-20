import NumericalAdapters.Operation
import NumericalAdapters.Representation
import NumericalAdapters.Profiles
import NumericalAdapters.Scalar
import Mathlib.Analysis.Real.Sqrt

/-! Small operation bindings. A binding supplies guarded execution agreement;
the abstract theorem independently asks for the error profile it needs.
Families of bindings may be indexed by an explicit site, format or mode.
No family of operations or particular rounding policy is required globally. -/
noncomputable section
namespace NumericalAdapters.Providers
universe u v w

/-- Stored inputs represent mathematical operands. `model` is the specified
rounded operation, not the exact mathematical operation used by an error law. -/
structure Binding {A : Type u} {S : Type v} {F : Type w}
    (rep : S → A → Prop) (decode : F → Option ℝ) where
  model : A → ℝ
  guard : A → Prop
  run : S → F
  realizes : ∀ s x, rep s x → guard x → decode (run s) = some (model x)

namespace Binding
variable {A : Type u} {S : Type v} {F : Type w}
  {rep : S → A → Prop} {decode : F → Option ℝ}

/-- Refine an operation's site conditions without changing its stored execution. -/
def restrict (p : Binding rep decode) (guard : A → Prop)
    (implies : ∀ x, guard x → p.guard x) : Binding rep decode where
  model := p.model
  guard := guard
  run := p.run
  realizes := fun s x hs hg => p.realizes s x hs (implies x hg)

/-- Reuse the existing one-operation contract at any represented input family. -/
theorem realizesOn (p : Binding rep decode) {ι : Type*}
    (stored : ι → S) (inputs : ι → A) (h : ∀ i, rep (stored i) (inputs i)) :
    OperationRealizesOn (fun i => p.run (stored i)) decode
      (fun i => p.model (inputs i)) (fun i => p.guard (inputs i)) :=
  ⟨fun i hi => p.realizes _ _ (h i) hi⟩

theorem transfer (p : Binding rep decode) {spec : A → ℝ}
    {error : A → ℝ → ℝ → Prop}
    (law : OperationErrorOn spec p.model p.guard error)
    {s : S} {x : A} (hr : rep s x) (hg : p.guard x) :
    ∃ y, decode (p.run s) = some y ∧ error x (spec x) y :=
  ⟨p.model x, p.realizes s x hr hg, law.bound x hg⟩

end Binding

abbrev Unary {F : Type u} (decode : F → Option ℝ) :=
  Binding (ScalarRep decode) decode

abbrev Binary {F : Type u} (decode : F → Option ℝ) :=
  Binding (PairRep decode) decode

abbrev TripleRep {F : Type u} (decode : F → Option ℝ)
    (s : F × F × F) (x : ℝ × ℝ × ℝ) : Prop :=
  ScalarRep decode s.1 x.1 ∧ PairRep decode s.2 x.2

abbrev Ternary {F : Type u} (decode : F → Option ℝ) :=
  Binding (TripleRep decode) decode

/-- A cast uses a source representation and a separately decoded destination.
Its exact specification is identity; destination rounding is described by the
chosen error law. Cast support is not a field of the other providers. -/
abbrev Cast {S : Type u} {F : Type v}
    (source : S → Option ℝ) (destination : F → Option ℝ) :=
  Binding (ScalarRep source) destination

namespace Spec
def add (x : ℝ × ℝ) : ℝ := x.1 + x.2
def sub (x : ℝ × ℝ) : ℝ := x.1 - x.2
def mul (x : ℝ × ℝ) : ℝ := x.1 * x.2
def div (x : ℝ × ℝ) : ℝ := x.1 / x.2
def sqrt (x : ℝ) : ℝ := Real.sqrt x
def fma (x : ℝ × ℝ × ℝ) : ℝ := x.1 * x.2.1 + x.2.2
end Spec

/-- A structural write requires a representation proof, not an arithmetic
rounding assumption. This includes zero/unit writes when the backend supplies
their representations. -/
def constant {F : Type u} (decode : F → Option ℝ) (word : F) (value : ℝ)
    (h : decode word = some value) : Binding (fun (_ _ : Unit) => True) decode where
  model := fun _ => value
  guard := fun _ => True
  run := fun _ => word
  realizes := fun _ _ _ _ => h

theorem constant_exact {F : Type u} (decode : F → Option ℝ) (word : F) (value : ℝ)
    (h : decode word = some value) :
    Profiles.ExactProfile (fun _ : Unit => value)
      (constant decode word value h).model (constant decode word value h).guard :=
  ⟨fun _ _ => rfl⟩

/-- Compatibility with an analysis that requests only addition and multiplication. -/
def scalarAdd {F : Type u} {exec : ScalarExecution F} {model : ScalarModel}
    {guards : ScalarGuards} (h : RealizesOn exec model guards) : Binary exec.decode where
  model := fun x => model.add x.1 x.2
  guard := fun x => guards.add x.1 x.2
  run := fun s => exec.add s.1 s.2
  realizes := fun _s _x hs hg => h.add _ _ _ _ hs.1 hs.2 hg

def scalarMul {F : Type u} {exec : ScalarExecution F} {model : ScalarModel}
    {guards : ScalarGuards} (h : RealizesOn exec model guards) : Binary exec.decode where
  model := fun x => model.mul x.1 x.2
  guard := fun x => guards.mul x.1 x.2
  run := fun s => exec.mul s.1 s.2
  realizes := fun _s _x hs hg => h.mul _ _ _ _ hs.1 hs.2 hg

end NumericalAdapters.Providers
