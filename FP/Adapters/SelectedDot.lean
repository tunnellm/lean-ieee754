import FP.Adapters.SelectedSum
import NumericalAdapters.DotAnalysis

/-! Two zero-started inner products. Separate executes product then
accumulator addition. Fused executes exactly one FMA at each index. -/
noncomputable section
namespace FP.Adapters.Selected.Dot
open FP.IEEE NumericalAdapters ModeProfile DotAnalysis

inductive Action where
  | product | accumulate | fused
  deriving DecidableEq

variable (I : Interchange) [I.Valid] (m : Mode) (a b : ℕ → I.Word)

def separate : ℕ → Logged (ℕ × Action) I.Word
  | 0 => Logged.pure (positiveZero I)
  | n+1 => Logged.bind (separate n) fun s =>
      Logged.bind (EventLog.record (n, .product) ((mul I m).run (a n,b n))) fun p =>
        EventLog.record (n, .accumulate) ((add I m).run (s,p))

def fused : ℕ → Logged (ℕ × Action) I.Word
  | 0 => Logged.pure (positiveZero I)
  | n+1 => Logged.bind (fused n) fun s =>
      EventLog.record (n, .fused) ((fma I m).run (a n,b n,s))

def chain : ℕ → Result I.Word
  | 0 => Result.pure (positiveZero I)
  | n+1 => (chain n).bind (fun s => Software.fma I (toIEEE m) (a n) (b n) s)

theorem separate_total (n : ℕ) :
    EventLog.collapse (separate I m a b n) = Software.dot I (toIEEE m) a b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [separate, EventLog.collapse_bind, ih, EventLog.collapse_record, Software.dot]
    rfl

theorem fused_total (n : ℕ) : EventLog.collapse (fused I m a b n) = chain I m a b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fused, EventLog.collapse_bind, ih, EventLog.collapse_record, chain]
    rfl

def result (r : Logged (ℕ × Action) I.Word) := Logged.observe r (RichIEEE.reader I)

theorem flags (r : Logged (ℕ × Action) I.Word) (f : Signal) :
    (result I r).flags.map (· f) = some true ↔ ∃ e ∈ r.sites, e.raised f = true := by
  change some (Logged.finish FlagSet.clear r f) = some true ↔ _
  simp [Logged.finish_iff, FlagSet.clear]

variable (x y : ℕ → ℝ)

def model : ℕ → ℝ
  | 0 => 0
  | n+1 => ModeProfile.round I.format m (x n * y n + model n)

def budget (n : ℕ) := ∑ i ∈ Finset.range n,
  charge I m (x i * y i) (model I m x y i)

omit [I.Valid] in
theorem fused_error (n : ℕ) :
    |model I m x y n - ∑ i ∈ Finset.range n, x i * y i| ≤ budget I m x y n := by
  unfold budget
  induction n with
  | zero => simp [model]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, model]
    have h := ModeProfile.mixed I.format m (x n*y n + model I m x y n)
    unfold Error.MixedError at h
    unfold charge at *
    rw [abs_le] at *
    constructor <;> linarith

variable (ha : ∀ i, I.decode? (a i) = some (x i)) (hb : ∀ i, I.decode? (b i) = some (y i))
include ha hb

theorem fused_bound (n : ℕ)
    (hg : ∀ i < n, InRange I.format m (x i * y i + model I m x y i)) :
    ∃ z, (result I (fused I m a b n)).finiteOnly = some z ∧
      |z - ∑ i ∈ Finset.range n, x i * y i| ≤ budget I m x y n := by
  refine ⟨_, ?_, fused_error I m x y n⟩
  rw [result, Logged.observe_finite]
  induction n with
  | zero => exact decode_zero I
  | succ n ih =>
    exact (fma I m).finite (a n,b n,(fused I m a b n).value)
      (x n,y n,model I m x y n) ⟨ha n,hb n,ih (fun i hi => hg i (by omega))⟩ trivial
      (hg n (by omega))

theorem separate_bound (n : ℕ)
    (hg : SafeTrace (InRange I.format m) (ModeProfile.round I.format m) x y n) :
    ∃ z, (result I (separate I m a b n)).finiteOnly = some z ∧
      |z - ∑ i ∈ Finset.range n, x i * y i| ≤
        Error.growth (u I.format m) (2*n) * dotMass x y n +
          dotResidual (u I.format m) (eta I.format m) n := by
  refine ⟨_, ?_, roundedDot_mixed_error (u_pos _ _).le (eta_pos _ _).le _ _
    (fun z _ => ModeProfile.mixed _ _ z) x y n hg⟩
  rw [result, Logged.observe_finite]
  induction n with
  | zero => exact decode_zero I
  | succ n ih =>
    have hp := (mul I m).finite (a n,b n) (x n,y n) ⟨ha n,hb n⟩ trivial (hg n (by omega)).1
    exact (add I m).finite ((separate I m a b n).value, ((mul I m).run (a n,b n)).value)
      (roundedDot (ModeProfile.round I.format m) x y n, ModeProfile.round I.format m (x n*y n))
      ⟨ih (fun i hi => hg i (by omega)),hp⟩ trivial (hg n (by omega)).2

end FP.Adapters.Selected.Dot
