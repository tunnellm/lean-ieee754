import NumericalAdapters.Algorithms.CGS

namespace NumericalAdapters.Algorithms.CGS.Tests

noncomputable def exactOps : Ops ℝ := ⟨0,1,(·+·),(·*·),Neg.neg,(·/·),Real.sqrt⟩

def identity2 : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0

theorem identity_exact : (aux exactOps identity2 2).1 = identity2 ∧
    (aux exactOps identity2 2).2 = identity2 := by
  constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [aux,step,roff,residual,norm,VectorKernels.normRun,coeff,row,
      StateUpdates.masked,Reduction.sequentialDot,Fin.foldl_succ,Fin.foldl_zero,Fin.val_mk,exactOps,identity2] <;>
    dsimp <;> norm_num [Fin.foldl_zero,Fin.foldl_succ]

/-- Expression-size interpretation, used only to detect schedule changes.
It counts arithmetic expression nodes, not processor instructions or sharing. -/
def sizes : Ops ℕ :=
  ⟨0,0,fun a b => a+b+1,fun a b => a+b+1,id,fun a b => a+b+1,fun a => a+1⟩

def inputs : Fin 2 → Fin 2 → ℕ := fun _ _ => 0

/-- A downstream consumer requests independent operation suppliers. Restricting
their guards for an exact or relative profile leaves this proof unchanged. -/
theorem supplied_two_columns {F : Type} (decode : F → Option ℝ) (zero one : F)
    (add mul div : Providers.Binary decode) (sqrt : Providers.Unary decode)
    (neg : F → F) (hz : decode zero = some 0) (hone : decode one = some 1)
    (hn : ∀ a x, decode a = some x → decode (neg a) = some (-x))
    (a : Fin 3 → Fin 2 → F) (A : Fin 3 → Fin 2 → ℝ) (ha : MatrixRep decode a A)
    (hg : ∀ k, k < 2 → (hk : k < 2) →
      Sites ⟨0,1,fun x y => add.model (x,y),fun x y => mul.model (x,y),Neg.neg,
        fun x y => div.model (x,y),sqrt.model⟩
      ⟨fun x y => add.guard (x,y),fun x y => mul.guard (x,y)⟩ sqrt.guard
      (fun x y => div.guard (x,y)) A
      (aux ⟨0,1,fun x y => add.model (x,y),fun x y => mul.model (x,y),Neg.neg,
        fun x y => div.model (x,y),sqrt.model⟩ A k) ⟨k,hk⟩) :
    StateRep decode
      (aux ⟨zero,one,fun a b => add.run (a,b),fun a b => mul.run (a,b),neg,
        fun a b => div.run (a,b),sqrt.run⟩ a 2)
      (aux ⟨0,1,fun x y => add.model (x,y),fun x y => mul.model (x,y),Neg.neg,
        fun x y => div.model (x,y),sqrt.model⟩ A 2) :=
  aux_transfer decode _ _ _ _ _ hz rfl hone hn
    ⟨fun a b x y ha hb hg => add.realizes (a,b) (x,y) ⟨ha,hb⟩ hg,
     fun a b x y ha hb hg => mul.realizes (a,b) (x,y) ⟨ha,hb⟩ hg⟩ sqrt.realizes
    (fun a b x y ha hb hg => div.realizes (a,b) (x,y) ⟨ha,hb⟩ hg) ha 2 hg

example : (aux sizes inputs 2).1 0 0 = 10 := by decide +kernel
example : (aux sizes inputs 2).2 0 1 = 23 := by decide +kernel
example : (aux sizes inputs 2).2 1 1 = 148 := by decide +kernel
example : (aux sizes inputs 2).1 0 1 = 185 := by decide +kernel

example {F : Type} (o : Ops F) (A : Fin 3 → Fin 0 → F) (t : ℕ) :
    aux o A t = aux o A 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [aux] using ih

example {F : Type} (o : Ops F) (A : Fin 2 → Fin 2 → F) (s : State F 2 2) :
    (step o A s 1).1 0 0 = s.1 0 0 ∧ (step o A s 1).2 1 0 = s.2 1 0 :=
  ⟨copied_Q o A s 1 0 (by decide) 0,copied_R o A s 1 0 (by decide) 1⟩

end NumericalAdapters.Algorithms.CGS.Tests

/-- info: 'NumericalAdapters.Algorithms.CGS.step_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Algorithms.CGS.step_transfer

/-- info: 'NumericalAdapters.Algorithms.CGS.aux_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Algorithms.CGS.aux_transfer

/-- info: 'NumericalAdapters.Algorithms.CGS.Tests.supplied_two_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Algorithms.CGS.Tests.supplied_two_columns
