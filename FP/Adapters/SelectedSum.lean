import FP.Adapters.Arithmetic
import FP.IEEE.Software.TotalReductions
import NumericalAdapters.Trajectory
import NumericalAdapters.Reduction

/-! A sum preserves the supplied tree exactly, including every zero node.
The sequential specialization starts at the first leaf for nonempty input. -/
noncomputable section
namespace FP.Adapters.Selected
open FP.IEEE Interchange NumericalAdapters ModeProfile

variable (I : Interchange) [I.Valid] (m : Mode)

def positiveZero : I.Word := (Datum.zero false).encode

theorem decode_zero : I.decode? (positiveZero I) = some 0 := by
  rw [← Datum.toRat?_decode]
  simp [positiveZero]

def sumLog (a : ℕ → I.Word) :=
  Logged.tree (Logged.pure (positiveZero I)) (fun i => Logged.pure (a i))
    (fun l r => EventLog.record BinaryOp.add ((add I m).run (l,r)))

theorem sum_agrees (a : ℕ → I.Word) (t : ReductionTree) :
    EventLog.collapse (sumLog I m a t) = Software.sumTree I (toIEEE m) a t := by
  unfold sumLog
  induction t with
  | zero => rfl
  | input i => rfl
  | add l r hl hr =>
    rw [Logged.tree, EventLog.collapse_bind, hl, Software.sumTree]
    simp only [EventLog.collapse_bind, hr, EventLog.collapse_record]
    rfl

def sum (a : ℕ → I.Word) (t : ReductionTree) :=
  Logged.observe (sumLog I m a t) (RichIEEE.reader I)

theorem sum_total (a : ℕ → I.Word) (t : ReductionTree) :
    sum I m a t = (RichIEEE.operation I (Software.sumTree I (toIEEE m) a)).apply t := by
  have he := sum_agrees I m a t
  unfold sum Logged.observe RichOp.apply RichIEEE.operation
  simp only [← he, EventLog.collapse, EventLog.observe_restore]
  rfl

theorem sequential_total (a : ℕ → I.Word) (n : ℕ) :
    sum I m a (sequentialTree 0 n) =
      (RichIEEE.operation I (Software.sequentialSum I (toIEEE m) a)).apply n :=
  sum_total I m a _

theorem sum_flags (a : ℕ → I.Word) (t : ReductionTree) (e : IEEE.Exception) :
    (sum I m a t).flags.map (· (EventLog.signal e)) = some true ↔
      ∃ f ∈ Software.sumEvents I (toIEEE m) a t, f e = true := by
  rw [sum_total, RichIEEE.operation_flag, Option.some.injEq]
  exact Software.sumTree_flags_iff _ _ _ _ _

def plus (x y : ℝ) := ModeProfile.round I.format m (x+y)
def plusGuard (x y : ℝ) := InRange I.format m (x+y)
def charge (x y : ℝ) := u I.format m * |x+y| + eta I.format m

theorem sum_bound (a : ℕ → I.Word) (t : ReductionTree) (x : ℕ → ℝ)
    (hx : ∀ i, I.decode? (a i) = some (x i))
    (hg : Reduction.Guards (plus I m) (plusGuard I m) 0 x t) :
    ∃ z, (sum I m a t).finiteOnly = some z ∧
      |z - t.eval 0 (· + ·) x| ≤ Reduction.budget (plus I m) (charge I m) (fun _ => 0) x t := by
  refine ⟨t.eval 0 (plus I m) x, ?_, ?_⟩
  · rw [sum_total, show ∀ s, ((RichIEEE.operation I (Software.sumTree I (toIEEE m) a)).apply s).finiteOnly =
        I.decode? (Software.sumTree I (toIEEE m) a s).value from
          RichIEEE.operation_finite I (Software.sumTree I (toIEEE m) a)]
    have hval : (Software.sumTree I (toIEEE m) a t).value =
        t.eval (positiveZero I) (fun l r => ((add I m).run (l,r)).value) a := by
      clear hg
      induction t with
      | zero => rfl
      | input i => rfl
      | add l r hl hr =>
        simp only [Software.sumTree, Result.bind, hl, hr, ReductionTree.eval]
        rfl
    rw [hval]
    exact Reduction.eval_transfer (rep := ScalarRep I.decode?)
      (run := fun l r => ((add I m).run (l,r)).value)
      (add := plus I m) (guard := plusGuard I m)
      (fun l r x y hl hr ho => (add I m).finite (l,r) (x,y) ⟨hl,hr⟩ trivial ho) (decode_zero I) hx t hg
  · exact Reduction.local_error_on_leaves (plus I m) (plusGuard I m) (charge I m) (fun _ => 0) x x
      (fun l r _ => ModeProfile.mixed I.format m (l+r)) t (by simp) hg

end FP.Adapters.Selected
