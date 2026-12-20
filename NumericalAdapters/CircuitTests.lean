import NumericalAdapters.Circuit
import NumericalAdapters.Error.Mixed

namespace NumericalAdapters.Circuit.Tests
open scoped Classical
noncomputable section

private theorem pow_split (n : ℕ) : 2^(n+1) = 2^n+2^n := by
  rw [pow_succ]; omega

/-- Reconstruction of depth-dependent blocks reuses the existing join/reindex
rules; no numerical backend is required. -/
def blockJoin {F : Type*} (n : ℕ) (children : Fin 2 → Fin (2^n) → F) : Fin (2^(n+1)) → F :=
  fun i => Fin.addCases (children 0) (children 1) (Fin.cast (pow_split n) i)

abbrev BlockCode (Leaf : Type*) (n : ℕ) := Code Leaf (fun _ => Unit) (fun _ _ => 2) n

theorem block_join_rep {F : Type*} {decode : F → Option ℝ} (n : ℕ)
    {words : Fin 2 → Fin (2^n) → F} {values : Fin 2 → Fin (2^n) → ℝ}
    (hr : ∀ i, FunctionRep decode (words i) (values i)) :
    FunctionRep decode (blockJoin n words) (blockJoin n values) :=
  functionRep_reindex (DependentSchedule.vector_join (hr 0) (hr 1)) (Fin.cast (pow_split n))

theorem block_consumer {Leaf F : Type*} {decode : F → Option ℝ}
    (words : Leaf → Fin 1 → F) (values : Leaf → Fin 1 → ℝ)
    (hr : ∀ label, FunctionRep decode (words label) (values label))
    {n : ℕ} (code : BlockCode Leaf n) :
    FunctionRep decode (eval words (fun n _ => blockJoin n) code)
      (eval values (fun n _ => blockJoin n) code) := by
  have hg : Guards values (fun n _ => blockJoin n) (fun _ => True) (fun _ _ _ => True) code := by
    induction code with
    | leaf label => trivial
    | node n label children ih => exact ⟨fun i => ih i,trivial⟩
  exact transfer (W := fun n => Fin (2^n) → F) (V := fun n => Fin (2^n) → ℝ)
    (rep := fun _ => FunctionRep decode) (storedLeaf := words) (leaf := values)
    (run := fun n _ => blockJoin (F := F) n) (join := fun n _ => blockJoin (F := ℝ) n)
    (leafGuard := fun _ => True) (nodeGuard := fun _ _ _ => True) (fun l _ => hr l)
    (fun n _ _ _ h _ => block_join_rep n h) code hg

-- Four singleton leaves reconstruct two pairs, then a length-four block.
def fourBlocks : BlockCode (Fin 4) 2 :=
  .node 1 () (fun i => .node 0 () (fun j => .leaf ⟨2*i.val+j.val,by omega⟩))

example {F : Type*} {decode : F → Option ℝ} (words : Fin 4 → F) (values : Fin 4 → ℝ)
    (hr : ∀ i, decode (words i) = some (values i)) :
    FunctionRep decode (eval (fun i _ => words i) (fun n _ => blockJoin n) fourBlocks)
      (eval (fun i _ => values i) (fun n _ => blockJoin n) fourBlocks) :=
  block_consumer _ _ (fun i _ => hr i) fourBlocks

inductive Combine where
  | add
  | copy
  deriving DecidableEq

abbrev scalarArity (_ : ℕ) (label : Combine) : ℕ :=
  match label with | .add => 2 | .copy => 1

def scalarJoin {F : Type*} (add : F → F → F) (n : ℕ) (label : Combine)
    (xs : Fin (scalarArity n label) → F) : F := match label with
  | .add => add (xs 0) (xs 1)
  | .copy => xs 0

def scalarGuard (guard : ℝ → ℝ → Prop) (n : ℕ) (label : Combine)
    (xs : Fin (scalarArity n label) → ℝ) : Prop := match label with
  | .add => guard (xs 0) (xs 1)
  | .copy => True

def scalarProfile (u eta : ℝ) (n : ℕ) (label : Combine)
    (xs : Fin (scalarArity n label) → ℝ) (out : ℝ) : Prop := match label with
  | .add => Error.MixedError u eta (xs 0+xs 1) out
  | .copy => out=xs 0

/-- A second independent consumer retains each add's mixed law at its computed
children; copy nodes are exact. The guard tree is specific to the chosen order. -/
theorem scalar_consumer {F : Type*} {decode : F → Option ℝ}
    (nativeAdd : F → F → F) (add : ℝ → ℝ → ℝ) (guard : ℝ → ℝ → Prop)
    {u eta : ℝ} (hr : ∀ a b x y, decode a = some x → decode b = some y → guard x y →
      decode (nativeAdd a b) = some (add x y))
    (he : ∀ x y, guard x y → Error.MixedError u eta (x+y) (add x y))
    (words : Fin 3 → F) (values : Fin 3 → ℝ) (inputs : ∀ i, decode (words i) = some (values i))
    {n : ℕ} (code : Code (Fin 3) (fun _ => Combine) scalarArity n)
    (hg : Guards values (scalarJoin add) (fun _ => True) (scalarGuard guard) code) :
    decode (eval words (scalarJoin nativeAdd) code) = some (eval values (scalarJoin add) code) ∧
      ProfilesAt values (scalarJoin add) (fun _ _ => True) (scalarProfile u eta) code := by
  apply transfer_with_profiles (rep := fun _ => ScalarRep decode) (fun i _ => inputs i) _
    (fun _ _ => trivial) _ code hg
  · intro n label a x hx hguard
    cases label with
    | add => exact hr _ _ _ _ (hx 0) (hx 1) hguard
    | copy => exact hx 0
  · intro n label xs hguard
    cases label with
    | add => exact he _ _ hguard
    | copy => rfl

-- Left and right associated sums share their exact real expression but keep
-- different rounded evaluation schedules. Copy nodes only align circuit depth.
def leftSum : Code (Fin 3) (fun _ => Combine) scalarArity 2 :=
  .node 1 .add (fun i => if i=0 then .node 0 .add (fun j => if j=0 then .leaf 0 else .leaf 1)
    else .node 0 .copy (fun _ => .leaf 2))

def rightSum : Code (Fin 3) (fun _ => Combine) scalarArity 2 :=
  .node 1 .add (fun i => if i=0 then .node 0 .copy (fun _ => .leaf 0)
    else .node 0 .add (fun j => if j=0 then .leaf 1 else .leaf 2))

example (add : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) :
    eval x (scalarJoin add) leftSum = add (add (x 0) (x 1)) (x 2) := rfl
example (add : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) :
    eval x (scalarJoin add) rightSum = add (x 0) (add (x 1) (x 2)) := rfl

-- A deliberately weak additive-error model shows why schedule equality is
-- not inferred. This is a mathematical counterexample, not an IEEE binding.
private def toyAdd (x y : ℝ) : ℝ := if x+y=1 then 0 else x+y

example (x y : ℝ) : Error.MixedError 0 1 (x+y) (toyAdd x y) := by
  by_cases h : x+y=1 <;> simp [Error.MixedError,toyAdd,h]

example : eval ![(2:ℝ),-1,1] (scalarJoin toyAdd) leftSum ≠
    eval ![(2:ℝ),-1,1] (scalarJoin toyAdd) rightSum := by
  change toyAdd (toyAdd 2 (-1)) 1 ≠ toyAdd 2 (toyAdd (-1) 1)
  norm_num [toyAdd]

end
end NumericalAdapters.Circuit.Tests

/-- info: 'NumericalAdapters.Circuit.transfer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Circuit.transfer

/-- info: 'NumericalAdapters.Circuit.profiles' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Circuit.profiles

/-- info: 'NumericalAdapters.Circuit.transfer_with_profiles' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Circuit.transfer_with_profiles

/-- info: 'NumericalAdapters.Circuit.Tests.block_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Circuit.Tests.block_consumer

/-- info: 'NumericalAdapters.Circuit.Tests.scalar_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Circuit.Tests.scalar_consumer
