import FP.Adapters.ArithmeticAudit
import FP.IEEE.Software.TotalReductions
import FP.IEEE.FlagGroups

/-! Evaluation of explicitly typed software operations. A chosen sequence
fixes every rounding site. The relation determines the whole result, including
NaN encodings and local exceptions under FP's documented choices. -/
namespace FP.Adapters
open FP.IEEE Interchange Software ArithmeticAudit

structure Evaluation (α : Type) where
  run : Result α
  allows : Result α → Prop
  correct : ∀ r, allows r ↔ r = run

namespace Evaluation
variable {α β : Type}

theorem replay (a : Evaluation α) {r s : Result α} (hr : a.allows r) (hs : a.allows s) :
    r = s := ((a.correct r).mp hr).trans ((a.correct s).mp hs).symm

/-- Only the first result's stored value is passed to the second computation.
Earlier flags remain sticky, including on exceptional continuations. -/
def bind (a : Evaluation α) (k : α → Evaluation β) : Evaluation β where
  run := a.run.bind fun x => (k x).run
  allows out := ∃ r s, a.allows r ∧ (k r.value).allows s ∧
    out = ⟨s.value, Flags.union r.flags s.flags⟩
  correct out := by
    constructor
    · rintro ⟨r,s,hr,hs,rfl⟩
      rw [(k r.value).correct s] at hs
      subst s
      rw [(a.correct r).mp hr]
      rfl
    · rintro rfl
      exact ⟨_,_,(a.correct _).mpr rfl,((k a.run.value).correct _).mpr rfl,rfl⟩

theorem step (a : Evaluation α) (k : α → Evaluation β) (env : Env) :
    env.run (fun _ => (a.bind k).run) =
      let first := env.run (fun _ => a.run)
      first.2.run (fun _ => (k first.1).run) :=
  env.run_bind (fun _ => a.run) (fun v _ => (k v).run)

theorem sticky (a : Evaluation α) (k : α → Evaluation β) (env : Env) (e : Exception) :
    (env.run (fun _ => (a.bind k).run)).2.flags e = true ↔
      env.flags e = true ∨ a.run.flags e = true ∨ (k a.run.value).run.flags e = true := by
  rw [step]
  exact env.run_pair (fun _ => a.run) (fun v _ => (k v).run) e

/-- A same-type variable, parameter or return copies all bits, even for an
sNaN. An explicitly requested arithmetic conversion is a separate site. -/
def store (I : Interchange) (x : I.Word) : Evaluation I.Word :=
  ⟨copy I x,fun r => r = Result.pure x,fun _ => Iff.rfl⟩

theorem reuse (I : Interchange) (x : I.Word) (k : I.Word → Evaluation α) :
    ((store I x).bind k).run = (k x).run := Result.pure_bind x (fun w => (k w).run)

def cast (S D : Interchange) [D.Valid] (m : RoundingMode) (x : S.Word) : Evaluation D.Word :=
  ⟨convert S D m x,Spec.Conversion S D m x,fun _ => conversion_iff x⟩

def binary (A B D : Interchange) [D.Valid] (op : BinaryOp) (m : RoundingMode)
    (x : A.Word) (y : B.Word) : Evaluation D.Word :=
  ⟨mixedBinary A B D op m x y,Spec.MixedArithmetic A B D op m x y,fun _ => mixed_iff op x y⟩

def divide (A B D : Interchange) [D.Valid] (m : RoundingMode) (x : A.Word) (y : B.Word) :
    Evaluation D.Word :=
  ⟨mixedDiv A B D m x y,Spec.Division A B D m x y,fun _ => division_iff x y⟩

def root (A D : Interchange) [D.Valid] (m : RoundingMode) (x : A.Word) : Evaluation D.Word :=
  ⟨mixedSqrt A D m x,Spec.Sqrt A D m x,fun _ => sqrt_iff x⟩

def fused (A B C D : Interchange) [D.Valid] (m : RoundingMode)
    (x : A.Word) (y : B.Word) (z : C.Word) : Evaluation D.Word :=
  ⟨mixedFma A B C D m x y z,Spec.Fma A B C D m x y z,fun _ => fma_iff x y z⟩

def separate (A B C P D : Interchange) [P.Valid] [D.Valid] (pm am : RoundingMode)
    (x : A.Word) (y : B.Word) (z : C.Word) : Evaluation D.Word :=
  (binary A B P .mul pm x y).bind fun p => binary P C D .add am p z

/-- A function with explicit argument and return types. Each boundary can
be a store or conversion. The function sees only the argument word. -/
def call (P R D : Interchange) (arg : Evaluation P.Word)
    (body : P.Word → Evaluation R.Word) (ret : R.Word → Evaluation D.Word) :=
  arg.bind fun x => (body x).bind ret

theorem call_result (P R D : Interchange) (arg : Evaluation P.Word)
    (body : P.Word → Evaluation R.Word) (ret : R.Word → Evaluation D.Word) :
    let r := call P R D arg body ret
    let mid := (body arg.run.value).run
    let out := (ret mid.value).run
    r.run.value = out.value ∧
      ∀ e, r.run.flags e = true ↔ arg.run.flags e = true ∨ mid.flags e = true ∨
        out.flags e = true := by
  exact ⟨rfl,fun e => by simp [call, bind, Result.bind, Flags.union]⟩

theorem sum_unique (I : Interchange) [I.Valid] (m : RoundingMode) (x : ℕ → I.Word)
    (t : ReductionTree) (r : Result I.Word) :
    Spec.SumEvaluation I m x t r ↔ r = sumTree I m x t := by
  refine ⟨fun h => ?_,fun h => h.symm ▸ sumTree_spec I m x t⟩
  induction h with
  | zero | input => rfl
  | add _ _ h il ir =>
    rw [(binary_iff _ _ _).mp h, il, ir]
    rfl

theorem dot_unique (I : Interchange) [I.Valid] (m : RoundingMode) (x y : ℕ → I.Word)
    (n : ℕ) (r : Result I.Word) :
    Spec.DotEvaluation I m x y n r ↔ r = dot I m x y n := by
  refine ⟨fun h => ?_,fun h => h.symm ▸ dot_spec I m x y n⟩
  induction h with
  | zero => rfl
  | succ _ hm ha ih =>
    rw [(binary_iff _ _ _).mp ha,(binary_iff _ _ _).mp hm,ih]
    rfl

/-- A lexical mode selection passes a single value to the block. With
no override the block reads the supplied environment. Returning restores
the outer mode and accumulates every local exception. -/
def block (env : Env) (override : Option RoundingMode) (body : RoundingMode → Evaluation α) :=
  env.run (fun active => (body (override.getD active)).run)

theorem block_spec (env : Env) (override : Option RoundingMode)
    (body : RoundingMode → Evaluation α) :
    let chosen := override.getD env.mode
    let r := block env override body
    r.1 = (body chosen).run.value ∧ r.2.mode = env.mode ∧
    ∀ e, r.2.flags e = true ↔ env.flags e = true ∨ (body chosen).run.flags e = true :=
  ⟨rfl,rfl,env.run_indicator (fun active => (body (override.getD active)).run)⟩

theorem dynamic (env : Env) (m : RoundingMode) (body : RoundingMode → Evaluation α) :
    (env.setMode m).mode = m ∧ (env.setMode m).flags = env.flags ∧
    block (env.setMode m) none body = ((body m).run.value,
      (env.setMode m).raiseFlags (body m).run.flags) := ⟨rfl,rfl,rfl⟩

theorem default_mode : ({} : Env).mode = .nearestEven ∧ ({} : Env).flags = Flags.empty :=
  ⟨rfl,rfl⟩

end Evaluation
end FP.Adapters
