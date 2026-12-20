import TriangularProof
import FP.Adapters.SelectedSum

/-! Selected-mode descending triangular solve. Every masked product and
addition executes, even on a nonfinite vector or a zero pivot. -/
noncomputable section
namespace PortableTriangularFP.Selected
open FP.IEEE FP.Adapters FP.Adapters.Selected NumericalAdapters PortableTriangular

inductive Operation where
  | product | accumulate | subtract | divide
  deriving DecidableEq

variable (I : Interchange) [I.Valid] (m : Mode) {n : ℕ}

def provider : Native I.Word (ModeProfile.round I.format m) (ModeProfile.InRange I.format m) where
  exec := ⟨I.decode?, fun a b => ((add I m).run (a,b)).value,
    fun a b => ((mul I m).run (a,b)).value⟩
  zero := positiveZero I
  zero_rep := decode_zero I
  sub a b := ((sub I m).run (a,b)).value
  div a b := ((div I m).run (a,b)).value
  realizes := ⟨fun a b x y h k g => (add I m).finite (a,b) (x,y) ⟨h,k⟩ trivial g,
    fun a b x y h k g => (mul I m).finite (a,b) (x,y) ⟨h,k⟩ trivial g⟩
  sub_realizes a b x y h k g := (sub I m).finite (a,b) (x,y) ⟨h,k⟩ trivial g
  div_realizes a b x y h k d g := (div I m).finite (a,b) (x,y) ⟨h,k⟩ d g

def rowDot (i : Fin n) (x y : ℕ → I.Word) : ℕ → Logged (Fin n × Operation) I.Word
  | 0 => Logged.pure (positiveZero I)
  | k+1 => Logged.bind (rowDot i x y k) fun s =>
      Logged.bind (EventLog.record (i,.product) ((mul I m).run (x k,y k))) fun p =>
        EventLog.record (i,.accumulate) ((add I m).run (s,p))

theorem dot_value (i : Fin n) (x y : ℕ → I.Word) (k : ℕ) :
    (rowDot I m i x y k).value = dot (provider I m).zero (provider I m).exec.add
      (provider I m).exec.mul x y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (provider I m).exec.add (rowDot I m i x y k).value _ = _
    rw [ih]
    rfl

variable (a : Fin n → Fin n → I.Word) (rhs : Fin n → I.Word)

def rowLog (x : Fin n → I.Word) (i : Fin n) : Logged (Fin n × Operation) I.Word :=
  Logged.bind (rowDot I m i (entry (positiveZero I) (a i)) (mask (positiveZero I) x i) n)
    fun s => Logged.bind (EventLog.record (i,.subtract) ((sub I m).run (rhs i,s))) fun p =>
      EventLog.record (i,.divide) ((div I m).run (p,a i i))

def run : ℕ → Logged (Fin n × Operation) (Fin n → I.Word)
  | 0 => Logged.pure (fun _ => positiveZero I)
  | k+1 => Logged.bind (run k) fun x =>
      if h : k < n then
        let i : Fin n := ⟨n-1-k, by omega⟩
        Logged.bind (rowLog I m a rhs x i) fun r => Logged.pure (Function.update x i r)
      else Logged.pure x

theorem matrix (k : ℕ) :
    let p := provider I m
    (run I m a rhs k).value = trace p.zero p.exec.add p.exec.mul p.sub p.div a rhs k := by
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run, trace, Schedule.recurrence]
    simp only [Logged.bind, SiteComposition.Recorded.andThen, ih, step]
    split
    · simp only [rowLog, Logged.bind, SiteComposition.Recorded.andThen, Logged.pure,
        dot_value, row, trace]
      rfl
    · rfl

def outcome (i : Fin n) :=
  let r := run I m a rhs n
  Outcome.mk (r.value i) ((RichIEEE.reader I).read (r.value i)) (some (Logged.flags r))

theorem flags (i : Fin n) (f : Signal) :
    (outcome I m a rhs i).flags.map (· f) = some true ↔
      ∃ e ∈ (run I m a rhs n).sites, e.raised f = true := by
  simp [outcome, Logged.flags, List.any_eq_true]

theorem backward (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (ha : MatrixRep I.decode? a A) (hb : FunctionRep I.decode? rhs b)
    (upper : ∀ i j, j.val < i.val → A i j = 0)
    (hg : LoopGuards (ModeProfile.round I.format m) (ModeProfile.InRange I.format m) A b)
    (size : (2*n+2 : ℕ)*ModeProfile.u I.format m < 1) :
    ∃ x : Fin n → ℝ, (∀ i, (outcome I m a rhs i).finiteOnly = some (x i)) ∧
      BackwardError (Error.gamma (ModeProfile.u I.format m) (2*n+2))
        (fun i => rowFloor (ModeProfile.u I.format m) (ModeProfile.eta I.format m) n (A i i)) A b x := by
  obtain ⟨x,hx,he⟩ := native_mixed_backward (provider I m) (ModeProfile.u_pos _ _).le
    (ModeProfile.eta_pos _ _).le (fun z _ => ModeProfile.mixed _ _ z)
    a rhs A b ha hb upper hg size
  refine ⟨x,fun i => ?_,he⟩
  change ((RichIEEE.reader I).read ((run I m a rhs n).value i)).toReal? = _
  rw [(RichIEEE.reader I).agrees, matrix]
  exact hx i

end PortableTriangularFP.Selected

namespace PortableTriangularFP.Selected.Tests
open FP.IEEE NumericalAdapters
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

private noncomputable def solve1 (m : Mode) (pivot : fp32.Word) :=
  outcome fp32 m (n := 1) (fun _ _ => pivot) (fun _ => 0x3f800000#32) 0

example (m : Mode) : (solve1 m 0x3f800000#32).word.toNat = 0x3f800000 := by
  cases m <;> decide +kernel
example : (solve1 .towardZero 0#32).word.toNat = 0x7f800000 ∧
    (solve1 .towardZero 0x80000000#32).word.toNat = 0xff800000 ∧
    (solve1 .towardZero 0x80000000#32).flags.map (· .divideByZero) = some true := by
  decide +kernel

/-- The masked product infinity times zero is still visited. -/
example : (solve1 .towardPositive 0x7f800000#32).flags.map (· .invalid) = some true :=
  by decide +kernel

example (m : Mode) : (outcome fp64 m (n := 1) (fun _ _ => 0x3ff0000000000000#64)
    (fun _ => 0x3ff0000000000000#64) 0).word.toNat = 0x3ff0000000000000 := by
  cases m <;> decide +kernel

end PortableTriangularFP.Selected.Tests

/-- info: 'PortableTriangularFP.Selected.dot_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangularFP.Selected.dot_value

/-- info: 'PortableTriangularFP.Selected.matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangularFP.Selected.matrix

/-- info: 'PortableTriangularFP.Selected.flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangularFP.Selected.flags

/-- info: 'PortableTriangularFP.Selected.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangularFP.Selected.backward
