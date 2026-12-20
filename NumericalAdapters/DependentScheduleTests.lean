import NumericalAdapters.DependentSchedule

namespace NumericalAdapters.DependentScheduleTests
open DependentSchedule

def triangularStep {F : Type*} {n : ℕ} (run : (Fin n → F) → Fin n → F)
    (old : Fin n → F) (i : Fin n) : Fin n → F := Function.update old i (run old i)

/-- A local triangular kernel receives the represented computed tail. -/
theorem triangular_transfer {F : Type*} {n : ℕ} {decode : F → Option ℝ}
    {run : (Fin n → F) → Fin n → F} {model : (Fin n → ℝ) → Fin n → ℝ}
    {guard : (Fin n → ℝ) → Fin n → Prop}
    (kernel : ∀ i a x, (∀ j, i < j → decode (a j) = some (x j)) →
      guard x i → decode (run a i) = some (model x i))
    {a : Fin n → F} {x : Fin n → ℝ} (ha : FunctionRep decode a x)
    (hg : FoldGuards (fun x i => triangularStep model x i.rev)
      (fun x i => guard x i.rev) x (List.finRange n)) :
    FunctionRep decode (descending n (triangularStep run) a)
      (descending n (triangularStep model) x) := by
  apply descending_transfer (rep := FunctionRep decode) (guard := guard) ?_ ha hg
  intro a x i hr hi
  exact StateUpdates.update hr i (kernel i a x (fun j _ => hr j) hi)

example {F : Type*} (a : Fin 0 → F) (run : (Fin 0 → F) → Fin 0 → F) :
    descending 0 (triangularStep run) a = a := rfl

def joinStep {F : Type*} (head : ∀ (b : ℕ) (bs : List ℕ), Fin b → F)
    (b : ℕ) (bs : List ℕ) (tail : Fin bs.sum → F) : Fin (b::bs).sum → F :=
  Fin.addCases (head b bs) tail

def concatenate {F : Type*} (head : ∀ (b : ℕ) (bs : List ℕ), Fin b → F)
    (bs : List ℕ) : Fin bs.sum → F :=
  blocks (fun i : Fin 0 => Fin.elim0 i) (joinStep head) bs

theorem concatenate_transfer {F : Type*} {decode : F → Option ℝ}
    (head : ∀ (b : ℕ) (bs : List ℕ), Fin b → F) (values : ∀ (b : ℕ) (bs : List ℕ), Fin b → ℝ)
    (hh : ∀ (b : ℕ) (bs : List ℕ), FunctionRep decode (head b bs) (values b bs)) (bs : List ℕ) :
    FunctionRep decode (concatenate head bs) (concatenate values bs) := by
  apply blocks_transfer
    (rep := fun bs (a : Fin bs.sum → F) (x : Fin bs.sum → ℝ) => FunctionRep decode a x)
    (guard := fun _ _ _ => True) (fun i => Fin.elim0 i) ?_ bs ?_
  · intro b bs a x hr _
    exact vector_join (hh b bs) hr
  · induction bs with
    | nil => trivial
    | cons b bs ih => exact ⟨ih,trivial⟩

/-- Nonuniform blocks assemble a vector with the derived total dimension four. -/
theorem nonuniform {F : Type*} {decode : F → Option ℝ}
    (head : ∀ (b : ℕ) (bs : List ℕ), Fin b → F) (values : ∀ (b : ℕ) (bs : List ℕ), Fin b → ℝ)
    (hh : ∀ (b : ℕ) (bs : List ℕ), FunctionRep decode (head b bs) (values b bs)) :
    FunctionRep decode (concatenate head [1,3]) (concatenate values [1,3]) :=
  concatenate_transfer head values hh [1,3]

theorem split_reassemble {F : Type*} {decode : F → Option ℝ}
    {a : Fin (1+3) → F} {x : Fin (1+3) → ℝ} (ha : FunctionRep decode a x) :
    FunctionRep decode
      (Fin.addCases (fun i : Fin 1 => a (Fin.castAdd 3 i))
        (fun j : Fin 3 => a (Fin.natAdd 1 j)))
      (Fin.addCases (fun i : Fin 1 => x (Fin.castAdd 3 i))
        (fun j : Fin 3 => x (Fin.natAdd 1 j))) ∧
    Fin.addCases (fun i : Fin 1 => a (Fin.castAdd 3 i))
      (fun j : Fin 3 => a (Fin.natAdd 1 j)) = a :=
  ⟨vector_join (vector_split ha).1 (vector_split ha).2,split_join a⟩

/-- A supplied dimension equality transports both storage and interpretation. -/
theorem cast_vector {F : Type*} {decode : F → Option ℝ} {n m : ℕ}
    (hn : n = m) {a : Fin n → F} {x : Fin n → ℝ} (ha : FunctionRep decode a x) :
    FunctionRep decode (hn ▸ a) (hn ▸ x) :=
  cast_rep (fun n (a : Fin n → F) (x : Fin n → ℝ) => FunctionRep decode a x) hn ha

end NumericalAdapters.DependentScheduleTests

/-- info: 'NumericalAdapters.DependentScheduleTests.triangular_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.DependentScheduleTests.triangular_transfer

/-- info: 'NumericalAdapters.DependentScheduleTests.nonuniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.DependentScheduleTests.nonuniform

/-- info: 'NumericalAdapters.DependentSchedule.blocks_transfer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.DependentSchedule.blocks_transfer

/-- info: 'NumericalAdapters.DependentSchedule.cast_rep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.DependentSchedule.cast_rep
