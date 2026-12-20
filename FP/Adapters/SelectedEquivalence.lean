import FP.Adapters.SelectedSum
import FP.IEEE.Software.MixedArithmetic
import NumericalAdapters.Equivalence

namespace FP.Adapters.Selected
open FP.IEEE Interchange NumericalAdapters ModeProfile

/-- Two implementations of one binary site under a common format and
selector. Agreement includes overflow and flags. Finite inputs matter
because the NaN selection policies are separate specifications. -/
theorem same_binary (I : Interchange) [I.Valid] (m : Mode) (op : BinaryOp)
    {a b : I.Word} {x y : ℝ} (ha : I.decode? a = some x) (hb : I.decode? b = some y) :
    let l := ((binary I m op).rich.apply (a,b))
    let r := (RichIEEE.operation I (fun s : I.Word × I.Word =>
      Software.mixedBinary I I I op (toIEEE m) s.1 s.2)).apply (a,b)
    Outcome.Bitwise (RichIEEE.encoding I) (RichIEEE.encoding I) l r ∧
      Outcome.Agreement Eq id l r := by
  obtain ⟨p,hp,_⟩ := rational I ha
  obtain ⟨q,hq,_⟩ := rational I hb
  have h := Software.mixedBinary_same_finite I op (toIEEE m) a b p q hp hq
  let view := fun t : Result I.Word =>
    Outcome.mk t.value ((RichIEEE.reader I).read t.value) (some (EventLog.observe t.flags))
  have same (t : Result I.Word) :
      Outcome.Bitwise (RichIEEE.encoding I) (RichIEEE.encoding I) (view t) (view t) ∧
        Outcome.Agreement Eq id (view t) (view t) := by
    refine ⟨rfl,rfl,?_,⟨_,rfl,rfl⟩⟩
    change ((RichIEEE.reader I).read t.value).mapPayload id = (RichIEEE.reader I).read t.value
    cases (RichIEEE.reader I).read t.value <;> rfl
  change Outcome.Bitwise (RichIEEE.encoding I) (RichIEEE.encoding I) (view (Software.binary I op (toIEEE m) a b))
    (view (Software.mixedBinary I I I op (toIEEE m) a b)) ∧
    Outcome.Agreement Eq id (view (Software.binary I op (toIEEE m) a b))
      (view (Software.mixedBinary I I I op (toIEEE m) a b))
  rw [h]
  exact same _

end FP.Adapters.Selected
