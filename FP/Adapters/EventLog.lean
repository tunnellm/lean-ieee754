import FP.IEEE.Environment
import NumericalAdapters.Sticky

/-! Executable transport between the software environment and neutral logs.
No projection intervenes between operations, including exceptional results. -/
namespace FP.Adapters.EventLog
open FP.IEEE NumericalAdapters

def exception : Signal → IEEE.Exception
  | .invalid => .invalid
  | .divideByZero => .divideByZero
  | .overflow => .overflow
  | .underflow => .underflow
  | .inexact => .inexact

def signal : IEEE.Exception → Signal
  | .invalid => .invalid
  | .divideByZero => .divideByZero
  | .overflow => .overflow
  | .underflow => .underflow
  | .inexact => .inexact

@[simp] theorem left_inv (s : Signal) : signal (exception s) = s := by cases s <;> rfl
@[simp] theorem right_inv (e : IEEE.Exception) : exception (signal e) = e := by cases e <;> rfl

def observe (f : Flags) : FlagSet := f ∘ exception
def restore (f : FlagSet) : Flags := f ∘ signal

@[simp] theorem restore_observe (f : Flags) : restore (observe f) = f := by
  funext e
  simp [restore, observe]

@[simp] theorem observe_restore (f : FlagSet) : observe (restore f) = f := by
  funext s
  simp [restore, observe]

variable {ι : Type*} {A B : Type}

/-- One site emits all the local flags of a single raw operation. -/
def record (i : ι) (r : Result A) : Logged ι A :=
  Logged.emit i r.value (observe r.flags)

/-- Forget ordering only when extracting a completed software result. -/
def collapse (r : Logged ι A) : Result A :=
  ⟨r.value, restore (Logged.flags r)⟩

@[simp] theorem collapse_record (i : ι) (r : Result A) : collapse (record i r) = r := by
  simp [collapse, record, Logged.emit, Logged.flags, restore, observe, Function.comp_def]

theorem collapse_bind (r : Logged ι A) (k : A → Logged ι B) :
    collapse (Logged.bind r k) = (collapse r).bind (fun a => collapse (k a)) := by
  unfold collapse
  rw [Logged.flags_bind]
  rfl

theorem run (env : Env) (op : RoundingMode → Logged ι A) :
    env.run (fun m => collapse (op m)) =
      ((op env.mode).value, { env with flags := restore (Logged.finish (observe env.flags) (op env.mode)) }) := by
  have h : restore (Logged.finish (observe env.flags) (op env.mode)) =
      Flags.union (restore (observe env.flags)) (restore (Logged.flags (op env.mode))) := rfl
  rw [h, restore_observe]
  rfl

theorem run_iff (env : Env) (op : RoundingMode → Logged ι A) (e : IEEE.Exception) :
    (env.run (fun m => collapse (op m))).2.flags e = true ↔
      env.flags e = true ∨ ∃ event ∈ (op env.mode).sites, event.raised (signal e) = true := by
  rw [run]
  change Logged.finish _ _ (signal e) = true ↔ _
  rw [Logged.finish_iff]
  simp [observe]

end FP.Adapters.EventLog
