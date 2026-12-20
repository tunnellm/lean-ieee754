import FP.Adapters.SelectedBinary
import NumericalAdapters.Safety

/-! Executable certificates for software operations. No-flush compares
a nonzero exact argument with the projected stored value, independently
of the underflow flag and of hardware denormal handling. -/
namespace FP.Adapters.Selected.Safety
open FP.IEEE Interchange NumericalAdapters NumericalAdapters.Safety

variable (I : Interchange) [I.Valid] (m : Mode)

def report (op : BinaryOp) (a b : I.Word) : Trace BinaryOp I.Word :=
  let r := Software.binary I op (ModeProfile.toIEEE m) a b
  let input := (Datum.decode I a).toRat?.bind fun x =>
    (Datum.decode I b).toRat?.map (Software.binaryExact op x)
  let d := Datum.decode I r.value
  ⟨r.value, [⟨op,input,d.toRat?,d.isSubnormal,some (EventLog.observe r.flags)⟩]⟩

def separate (a b c : I.Word) : Trace BinaryOp I.Word :=
  (report I m .mul a b).andThen fun p => report I m .add p c

theorem result (a b c : I.Word) :
    (separate I m a b c).value =
      ((add I m).run (((mul I m).run (a,b)).value,c)).value := rfl

theorem clear (a b c : I.Word) (f : Signal)
    (h : check (.clear f) (separate I m a b c) = true) :
    let p := (mul I m).run (a,b)
    p.flags (EventLog.exception f) = false ∧
      ((add I m).run (p.value,c)).flags (EventLog.exception f) = false := by
  simp [separate,check,report,checkSite,SiteComposition.Recorded.andThen,
    EventLog.observe] at h
  exact h

theorem finite (a b c : I.Word) (h : check .finite (separate I m a b c) = true) :
    (I.decode? ((mul I m).run (a,b)).value).isSome = true ∧
    (I.decode? (separate I m a b c).value).isSome = true := by
  simp [separate,check,report,checkSite,SiteComposition.Recorded.andThen] at h
  rw [← Datum.toRat?_decode, ← Datum.toRat?_decode, Option.isSome_map, Option.isSome_map]
  exact h

theorem no_flush {a b : I.Word} {x y : ℚ}
    (ha : (Datum.decode I a).toRat? = some x) (hb : (Datum.decode I b).toRat? = some y)
    (op : BinaryOp) (h : check .noFlush (report I m op a b) = true) :
    ∃ z, I.decode? ((binary I m op).run (a,b)).value = some z ∧
      Normality.NoNonzeroFlush (Spec.binaryExact op x y) z := by
  have hs := sound _ _ h
  simp only [report, List.mem_singleton, forall_eq] at hs
  obtain ⟨q,r,hq,hr,hf⟩ := hs
  simp [ha,hb] at hq hr
  subst q
  refine ⟨(r : ℝ),?_,?_⟩
  · rw [← Datum.toRat?_decode]
    exact congrArg (Option.map (fun t : ℚ => (t : ℝ))) hr
  · rw [← Software.binaryExact_cast]
    exact hf

end FP.Adapters.Selected.Safety
