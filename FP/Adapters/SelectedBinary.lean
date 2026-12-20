import FP.Adapters.SelectedSite
import FP.Adapters.IEEESubtraction
import FP.IEEE.Software.Arithmetic

noncomputable section
namespace FP.Adapters.Selected
open FP.IEEE Interchange NumericalAdapters ModeProfile

theorem rational (I : Interchange) [I.Valid] {a : I.Word} {x : ℝ} (h : I.decode? a = some x) :
    ∃ q : ℚ, (Datum.decode I a).toRat? = some q ∧ (q : ℝ) = x := by
  have hp := Datum.toRat?_decode I a
  rw [h] at hp
  exact Option.map_eq_some_iff.mp hp

variable (I : Interchange) [I.Valid] (m : Mode)

def binary (op : BinaryOp) :
    Site I m (PairRep I.decode?) (fun x => Spec.binaryExact op x.1 x.2) (fun _ => True)
      (fun s => Spec.Arithmetic I op (toIEEE m) s.1 s.2) where
  run s := Software.binary I op (toIEEE m) s.1 s.2
  correct s := Software.binary_spec I op (toIEEE m) s.1 s.2
  finite := by
    rintro ⟨a,b⟩ ⟨x,y⟩ ⟨ha,hb⟩ _ ho
    obtain ⟨q,hq,rfl⟩ := rational I ha
    obtain ⟨r,hr,rfl⟩ := rational I hb
    dsimp only at ho ⊢
    rw [Software.binary_finite I op (toIEEE m) a b q r hq hr]
    have hs := Software.roundWithMode_spec I (toIEEE m) (Software.binaryExact op q r)
      (Software.binaryZeroSign op (toIEEE m) (Datum.decode I a) (Datum.decode I b))
    rw [Software.binaryExact_cast] at hs
    exact hs.finite ho

abbrev add := binary I m .add
abbrev sub := binary I m .sub
abbrev mul := binary I m .mul

/-- Stored inputs lie on a common lattice. Cancellation can therefore be
exact below the normal band even when the generic relative guard fails. -/
theorem cancellation (op : BinaryOp) (hop : op = .add ∨ op = .sub)
    {a b : I.Word} {x y : ℝ} (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (hx : I.format.Representable x) (hy : I.format.Representable y)
    (ht : |Spec.binaryExact op x y| < 2 * I.format.minNormal)
    (ho : InRange I.format m (Spec.binaryExact op x y)) :
    ((binary I m op).rich.apply (a,b)).finiteOnly = some (Spec.binaryExact op x y) := by
  have he : I.format.roundFinite (Spec.binaryExact op x y) = Spec.binaryExact op x y := by
    rcases hop with rfl | rfl
    · exact IEEEAddition.tiny_exact _ hx hy ht
    · exact IEEESubtraction.tiny_exact _ hx hy ht
  set z := Spec.binaryExact op x y
  have hi : z / I.format.quantum z = (Spec.roundInteger .nearestEven
      (z / I.format.quantum z) : ℝ) := (div_eq_iff (I.format.quantum_pos z).ne').mpr he.symm
  refine ((binary I m op).rich.realizes (a,b) (x,y) ⟨ha,hb⟩ ⟨trivial,ho⟩).trans ?_
  change some (Spec.roundWithMode I.format (toIEEE m) z) = some z
  rw [Spec.roundWithMode, hi, Spec.roundInteger_intCast]
  exact congrArg some he

end FP.Adapters.Selected
