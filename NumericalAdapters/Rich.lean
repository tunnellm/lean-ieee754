import NumericalAdapters.Observation
import NumericalAdapters.Sticky

/-! Rich observation is the default for a capable supplier. The raw value
continues through every site. Finite-only is a projection of the last
observation, with no assertion about flags or earlier intermediates. -/
namespace NumericalAdapters

structure Outcome (W P : Type*) where
  word : W
  observed : Observation P
  flags : Option FlagSet

namespace Outcome
variable {W P : Type*}

def finiteOnly (r : Outcome W P) : Option ℝ := r.observed.toReal?

/-- Discard only the payload. Neither the raw word nor flag evidence is
reconstructed from the lossy projection. -/
def mapPayload {Q : Type*} (r : Outcome W P) (f : P → Q) : Outcome W Q :=
  ⟨r.word, r.observed.mapPayload f, r.flags⟩

theorem map_finite {Q : Type*} (r : Outcome W P) (f : P → Q) :
    (r.mapPayload f).finiteOnly = r.finiteOnly := Observation.map_toReal _ _

end Outcome

/-- A capability for a raw operation with a known decoder. Execution is
stored as a single function returning both the word and its local report.
The optional report is absent when the supplier cannot observe flags. -/
structure RichOp (S W P : Type*) (decode : W → Option ℝ) where
  run : S → W × Option FlagSet
  reader : Observation.Reader W P decode

namespace RichOp
variable {S W P V Q : Type*} {decode : W → Option ℝ} {out : V → Option ℝ}

def apply (op : RichOp S W P decode) (s : S) : Outcome W P :=
  let r := op.run s
  ⟨r.1, op.reader.read r.1, r.2⟩

def finiteOnly (op : RichOp S W P decode) (s : S) : Option ℝ := (op.apply s).finiteOnly

theorem projection (op : RichOp S W P decode) (s : S) :
    op.finiteOnly s = decode (op.run s).1 := op.reader.agrees _

/-- Continue from a stored input, retaining prior flags. -/
def resume (op : RichOp W V Q out) (r : Outcome W P) : Outcome V Q :=
  let t := op.apply r.word
  { t with flags := FlagSet.combine r.flags t.flags }

def thenOp (first : RichOp S W P decode) (next : RichOp W V Q out) : RichOp S V Q out :=
  ⟨fun s =>
    let r := first.run s
    let t := next.run r.1
    (t.1, FlagSet.combine r.2 t.2), next.reader⟩

theorem then_apply (first : RichOp S W P decode) (next : RichOp W V Q out) (s : S) :
    (first.thenOp next).apply s = next.resume (first.apply s) := rfl

theorem then_finite (first : RichOp S W P decode) (next : RichOp W V Q out) (s : S) :
    (first.thenOp next).finiteOnly s = out (next.run (first.run s).1).1 :=
  projection _ _

/-- Transfer a guarded real specification directly from the raw execution. -/
theorem realizes (op : RichOp S W P decode) {model : S → ℝ} {guard : S → Prop}
    (h : OperationRealizesOn (fun s => (op.run s).1) decode model guard)
    (s : S) (hg : guard s) : op.finiteOnly s = some (model s) :=
  (op.projection s).trans (h.value s hg)

end RichOp

/-- Read a logged computation at the boundary with the incoming flags. -/
def Logged.observe {ι W P : Type*} {decode : W → Option ℝ}
    (r : Logged ι W) (reader : Observation.Reader W P decode)
    (initial : FlagSet := FlagSet.clear) : Outcome W P :=
  ⟨r.value, reader.read r.value, some (Logged.finish initial r)⟩

theorem Logged.observe_finite {ι W P : Type*} {decode : W → Option ℝ}
    (r : Logged ι W) (reader : Observation.Reader W P decode) (initial : FlagSet) :
    (Logged.observe r reader initial).finiteOnly = decode r.value := reader.agrees _

end NumericalAdapters
