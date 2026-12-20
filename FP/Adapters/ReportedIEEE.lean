import FP.Adapters.RichIEEE
import FP.Adapters.SelectedSite
import FP.IEEE.Software.FMA
import FP.IEEE.Software.Division
import FP.IEEE.Software.Sqrt
import NumericalAdapters.ReportedOp

/-! Full reports for FP operations. The neutral site contract refers to the
real-valued IEEE specification, independently of the algorithm used to run it. -/
namespace FP.Adapters.ReportedIEEE
open FP.IEEE Interchange NumericalAdapters

variable {I : Interchange}

def category : Datum I → Observation.Class
  | .zero .. => .zero
  | .subnormal .. => .subnormal
  | .normal .. => .normal
  | .infinity .. => .infinity
  | .quietNaN .. | .signalingNaN .. => .nan

noncomputable def words (I : Interchange) : WordSpec I.Word (BitVec (I.format.fractionBits - 1)) where
  category w := category (Datum.decode I w)
  negative := I.negative
  kind w := let d := Datum.decode I w; if d.isNaN then some d.isSignaling else none
  payload w := let d := Datum.decode I w; if d.isNaN then some (I.payload d.fields.fraction) else none
  value := I.value

private theorem sign (d : Datum I) :
    (RichIEEE.ofDatum d).Negative ↔ d.fields.negative = true := by
  cases d with
  | subnormal s f h =>
    have hp : 0 < f.toNat := Nat.pos_of_ne_zero (fun he => h (BitVec.eq_of_toNat_eq he))
    cases s <;> simp [RichIEEE.ofDatum, Observation.Negative, Datum.fields,
      Fields.rationalValue] <;> positivity
  | normal s e f h _ =>
    cases s <;> simp [RichIEEE.ofDatum, Observation.Negative, Datum.fields,
      Fields.rationalValue, h]
    · positivity
    · exact mul_neg_of_neg_of_pos (add_neg_of_nonpos_of_neg (by simp) (by simp)) (by positivity)
  | _ => rfl

theorem conforms (I : Interchange) [I.Valid] :
    (RichIEEE.reader I).Conforms (words I) := by
  constructor
  · intro w
    change (RichIEEE.ofDatum (Datum.decode I w)).classify = category _
    cases Datum.decode I w <;> rfl
  · intro w
    change (RichIEEE.ofDatum (Datum.decode I w)).Negative ↔ I.negative w = true
    rw [sign, ← Fields.negative_pack]
    change I.negative (Datum.decode I w).encode = true ↔ _
    simp
  · intro w
    simp only [RichIEEE.reader, words]
    cases Datum.decode I w <;> rfl
  · intro w
    simp only [RichIEEE.reader, words]
    cases Datum.decode I w <;> rfl
  · intro w
    simp only [RichIEEE.reader, words]
    have hv : ((Datum.decode I w).fields.rationalValue : ℝ) = I.value w := by
      rw [Fields.rationalValue_cast]
      change I.value (Datum.decode I w).encode = _
      rw [Datum.encode_decode]
    rw [← hv]
    cases Datum.decode I w <;> simp [category, RichIEEE.ofDatum, Observation.toReal?]

/-- Exception predicates can be read from a relational specification whenever
all permitted results agree on their flags. -/
def UniqueFlags {W : Type} (p : Result W → Prop) : Prop :=
  ∀ ⦃a b⦄, p a → p b → a.flags = b.flags

private theorem rounding {m x z} : UniqueFlags (Spec.Rounding I m x z) := by
  intro a b h k
  funext e
  cases e with
  | invalid => exact h.flags.invalid.trans k.flags.invalid.symm
  | divideByZero => exact h.flags.divideByZero.trans k.flags.divideByZero.symm
  | overflow => exact Bool.eq_iff_iff.mpr (h.flags.overflow.trans k.flags.overflow.symm)
  | inexact => exact Bool.eq_iff_iff.mpr (h.flags.inexact.trans k.flags.inexact.symm)
  | underflow => exact Bool.eq_iff_iff.mpr (h.flags.underflow.trans k.flags.underflow.symm)

private theorem singleton {f g : Flags} {e : IEEE.Exception}
    (h : ∀ i, f i = true ↔ i = e) (k : ∀ i, g i = true ↔ i = e) : f = g :=
  funext fun i => Bool.eq_iff_iff.mpr ((h i).trans (k i).symm)

private theorem nan {f g : Flags} {s : Bool}
    (h : f .invalid = s) (k : g .invalid = s)
    (p : ∀ e, e ≠ .invalid → f e = false) (q : ∀ e, e ≠ .invalid → g e = false) : f = g := by
  funext e
  by_cases he : e = .invalid
  · subst e; exact h.trans k.symm
  exact (p e he).trans (q e he).symm

variable {A B C D : Interchange} {m : RoundingMode}

theorem arithmetic_flags (op : BinaryOp) (a b : I.Word) :
    UniqueFlags (Spec.Arithmetic I op m a b) := by
  unfold Spec.Arithmetic
  generalize Spec.arithmeticCase _ _ _ _ _ = k
  cases k <;> intro _ _ h g
  · exact nan h.invalid g.invalid h.other g.other
  · exact singleton h.flags g.flags
  · exact h.2.trans g.2.symm
  · exact rounding h g

theorem mixed_flags (op : BinaryOp) (a : A.Word) (b : B.Word) :
    UniqueFlags (Spec.MixedArithmetic A B D op m a b) := by
  unfold Spec.MixedArithmetic
  generalize Spec.mixedCase _ _ _ _ _ _ = k
  cases k <;> intro _ _ h g
  · exact nan h.2.1 g.2.1 h.2.2 g.2.2
  · exact singleton h.flags g.flags
  · exact h.2.trans g.2.symm
  · exact rounding h g

theorem fma_flags (a : A.Word) (b : B.Word) (c : C.Word) :
    UniqueFlags (Spec.Fma A B C D m a b c) := by
  unfold Spec.Fma
  generalize Spec.fmaCase _ _ _ _ _ _ _ = k
  cases k <;> intro _ _ h g
  · exact nan h.2.1 g.2.1 h.2.2 g.2.2
  · exact singleton h.flags g.flags
  · exact h.2.trans g.2.symm
  · exact rounding h g

theorem division_flags (a : A.Word) (b : B.Word) :
    UniqueFlags (Spec.Division A B D m a b) := by
  unfold Spec.Division
  generalize Spec.divisionCase _ _ _ _ = k
  cases k <;> intro _ _ h g
  · exact nan h.2.1 g.2.1 h.2.2 g.2.2
  · exact singleton h.flags g.flags
  · exact h.2.trans g.2.symm
  · exact h.2.trans g.2.symm
  · exact singleton h.2 g.2
  · exact rounding h g

theorem sqrt_flags (a : A.Word) : UniqueFlags (Spec.Sqrt A D m a) := by
  intro _ _ h g
  unfold Spec.Sqrt at h g
  dsimp only at h g
  split_ifs at h g
  · exact nan h.2.1 g.2.1 h.2.2 g.2.2
  · exact h.2.trans g.2.symm
  · exact singleton h.flags g.flags
  · exact h.2.trans g.2.symm
  · exact singleton h.flags g.flags
  · exact rounding h g

theorem convert_flags (a : A.Word) : UniqueFlags (Spec.Conversion A D m a) := by
  intro _ _ h g
  unfold Spec.Conversion at h g
  dsimp only at h g
  split_ifs at h g
  · exact nan h.2.1 g.2.1 h.2.2 g.2.2
  · exact h.2.trans g.2.symm
  · exact rounding h g

def fields (I : Interchange) : Observation.Encoding I.Word (Fields I) :=
  ⟨Fields.unpack I, Fields.pack, Fields.pack_unpack I⟩

theorem fields_agree (I : Interchange) : (fields I).Agrees (fun w => (Datum.decode I w).fields) := by
  intro w
  simp [fields, Datum.decode]

/-- The implementation and reference relation have separate definitions.
The last two fields certify the implementation and rule out ambiguous reports. -/
structure Family (S : Type) (D : Interchange) where
  run : RoundingMode → S → Result D.Word
  reference : RoundingMode → S → Result D.Word → Prop
  correct : ∀ m s, reference m s (run m s)
  unique : ∀ m s, UniqueFlags (reference m s)

namespace Family
variable {S : Type} [D.Valid] (f : Family S D)

def rules (m : Mode) : SiteSpec S D.Word where
  result s w := ∃ flags, f.reference (ModeProfile.toIEEE m) s ⟨w, flags⟩
  raised s w e := ∃ flags, f.reference (ModeProfile.toIEEE m) s ⟨w, flags⟩ ∧
    flags (EventLog.exception e) = true

def op (m : Mode) : ReportedOp S D.Word (BitVec (D.format.fractionBits - 1)) D.decode? where
  run s := let r := f.run (ModeProfile.toIEEE m) s; (r.value, EventLog.observe r.flags)
  reader := RichIEEE.reader D

theorem refines (m : Mode) : (f.op m).Refines (f.rules m) := by
  constructor
  · exact fun s => ⟨_, f.correct _ s⟩
  · intro s e
    change (f.run (ModeProfile.toIEEE m) s).flags (EventLog.exception e) = true ↔ _
    constructor
    · exact fun h => ⟨_, f.correct _ s, h⟩
    · rintro ⟨flags, hp, he⟩
      rw [f.unique _ s (f.correct _ s) hp]
      exact he

def supplier : ReportedOp.Supplier S D.Word (BitVec (D.format.fractionBits - 1)) D.decode?
    f.rules where
  supports _ := True
  available _ := isTrue trivial
  supply m _ := ⟨f.op m, f.refines m⟩

theorem selected {ι : Type*} (plan : ModePlan ι) (i : ι) (s : S) :
    let p := (f.supplier.select plan (fun _ => trivial) i).val
    let r := f.run (ModeProfile.toIEEE (plan i)) s
    (p.run s).1 = r.value ∧ EventLog.restore (p.run s).2 = r.flags ∧
    p.rich.finiteOnly s = D.decode? r.value ∧ p.reader.Conforms (words D) :=
  ⟨rfl, EventLog.restore_observe _, (f.op (plan i)).rich.projection s, conforms D⟩

/-- A guarded numerical site can accompany a full report only after identifying
its execution with the selected function. -/
noncomputable def profile (m : Mode) {X : Type*} {rep : S → X → Prop}
    {v : X → ℝ} {domain : X → Prop} {spec : S → Result D.Word → Prop}
    (site : Selected.Site D m rep v domain spec)
    (same : site.run = f.run (ModeProfile.toIEEE m)) : (f.op m).Profile rep where
  model x := ModeProfile.round D.format m (v x)
  guard x := domain x ∧ ModeProfile.InRange D.format m (v x)
  realizes s x hr hg := by
    change D.decode? (f.run _ s).value = _
    rw [← same]
    exact site.finite s x hr hg.1 hg.2

end Family

def binary (I : Interchange) [I.Valid] (op : BinaryOp) : Family (I.Word × I.Word) I where
  run m p := Software.binary I op m p.1 p.2
  reference m p := Spec.Arithmetic I op m p.1 p.2
  correct m p := Software.binary_spec I op m p.1 p.2
  unique _ p := arithmetic_flags op p.1 p.2

def mixed (A B D : Interchange) [D.Valid] (op : BinaryOp) : Family (A.Word × B.Word) D where
  run m p := Software.mixedBinary A B D op m p.1 p.2
  reference m p := Spec.MixedArithmetic A B D op m p.1 p.2
  correct m p := Software.mixedBinary_spec A B D op m p.1 p.2
  unique _ p := mixed_flags op p.1 p.2

def div (A B D : Interchange) [D.Valid] : Family (A.Word × B.Word) D where
  run m p := Software.mixedDiv A B D m p.1 p.2
  reference m p := Spec.Division A B D m p.1 p.2
  correct m p := Software.mixedDiv_spec A B D m p.1 p.2
  unique _ p := division_flags p.1 p.2

def fma (A B C D : Interchange) [D.Valid] : Family (A.Word × B.Word × C.Word) D where
  run m p := Software.mixedFma A B C D m p.1 p.2.1 p.2.2
  reference m p := Spec.Fma A B C D m p.1 p.2.1 p.2.2
  correct m p := Software.mixedFma_spec A B C D m p.1 p.2.1 p.2.2
  unique _ p := fma_flags p.1 p.2.1 p.2.2

def sqrt (A D : Interchange) [D.Valid] : Family A.Word D where
  run := Software.mixedSqrt A D
  reference := Spec.Sqrt A D
  correct := Software.mixedSqrt_spec A D
  unique _ := sqrt_flags

def convert (A D : Interchange) [D.Valid] : Family A.Word D where
  run := Software.convert A D
  reference := Spec.Conversion A D
  correct := Software.convert_spec A D
  unique _ := convert_flags

end FP.Adapters.ReportedIEEE
