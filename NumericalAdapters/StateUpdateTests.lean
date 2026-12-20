import NumericalAdapters.StateUpdates
import NumericalAdapters.Providers

namespace NumericalAdapters.StateUpdateTests
open StateUpdates Providers

/-- Matrix and RHS updates use the same old pivot row, with inactive rows copied. -/
theorem coupled_matrix_rhs {F ι κ : Type*} {decode : F → Option ℝ}
    (add : Binary decode) (active : ι → Prop) [DecidablePred active] (pivot : ι)
    {matrix : ι → κ → F} {rhs : ι → F} {values : ι → κ → ℝ} {b : ι → ℝ}
    (hm : MatrixRep decode matrix values) (hb : FunctionRep decode rhs b)
    (gm : ∀ i, active i → ∀ j, add.guard (values i j,values pivot j))
    (gb : ∀ i, active i → add.guard (b i,b pivot)) :
    MatrixRep decode
      (fun i => masked active matrix (fun k j => add.run (matrix k j,matrix pivot j)) i)
      (fun i => masked active values (fun k j => add.model (values k j,values pivot j)) i) ∧
    FunctionRep decode (masked active rhs (fun i => add.run (rhs i,rhs pivot)))
      (masked active b (fun i => add.model (b i,b pivot))) := by
  constructor
  · exact masked_transfer
      (rep := fun (a : κ → F) (x : κ → ℝ) => ∀ j, ScalarRep decode (a j) (x j))
      active hm (fun i hi j =>
      add.realizes (matrix i j,matrix pivot j) (values i j,values pivot j)
        ⟨hm i j,hm pivot j⟩ (gm i hi j))
  · exact masked_transfer (rep := ScalarRep decode) active hb (fun i hi =>
      add.realizes (rhs i,rhs pivot) (b i,b pivot) ⟨hb i,hb pivot⟩ (gb i hi))

/-- A structural write is justified by decoding, including zero and unit. -/
theorem structural_writes {F ι : Type*} [DecidableEq ι] {decode : F → Option ℝ}
    {a : ι → F} {x : ι → ℝ} (h : FunctionRep decode a x)
    (i j : ι) (zero one : F) (hz : decode zero = some 0) (ho : decode one = some 1) :
    FunctionRep decode (Function.update (Function.update a i zero) j one)
      (Function.update (Function.update x i 0) j 1) :=
  update (update h i hz) j ho

def rowLayout (κ : Type*) : WriteLayout ((κ × Bool) ⊕ Unit) (κ × Bool) where
  address := Sum.inl
  owner := fun i => match i with | .inl k => some k | .inr _ => none
  covered := fun _ => rfl
  sound := by
    intro i k hi
    cases i with
    | inl j => exact congrArg Sum.inl (Option.some.inj hi).symm
    | inr _ => cases hi

def rowPairWrite {F κ : Type*} (first second : F × F → F)
    (old : ((κ × Bool) ⊕ Unit) → F) (k : κ × Bool) : F :=
  if k.2 then second (old (.inl (k.1,false)),old (.inl (k.1,true)))
  else first (old (.inl (k.1,false)),old (.inl (k.1,true)))

/-- Every pair reads the old state, even when its first output overwrites a source. -/
theorem disjoint_pairs {F κ : Type*} {decode : F → Option ℝ}
    (first second : Binary decode) {a : ((κ × Bool) ⊕ Unit) → F}
    {x : ((κ × Bool) ⊕ Unit) → ℝ} (h : FunctionRep decode a x)
    (hg : ∀ k, first.guard (x (.inl (k,false)),x (.inl (k,true))) ∧
      second.guard (x (.inl (k,false)),x (.inl (k,true)))) :
    FunctionRep decode
      (simultaneous (rowLayout κ) (rowPairWrite first.run second.run) a)
      (simultaneous (rowLayout κ) (rowPairWrite first.model second.model) x) ∧
    simultaneous (rowLayout κ) (rowPairWrite first.run second.run) a (.inr ()) = a (.inr ()) := by
  constructor
  · refine simultaneous_transfer (rep := ScalarRep decode) (rowLayout κ)
      (writeA := rowPairWrite first.run second.run)
      (writeX := rowPairWrite first.model second.model)
      (guard := fun s k =>
      first.guard (s (.inl (k.1,false)),s (.inl (k.1,true))) ∧
      second.guard (s (.inl (k.1,false)),s (.inl (k.1,true)))) ?_ h (fun k => hg k.1)
    intro a x hr k hk
    rcases k with ⟨k,bit⟩
    cases bit
    · exact first.realizes (a (.inl (k,false)),a (.inl (k,true)))
        (x (.inl (k,false)),x (.inl (k,true)))
        ⟨hr (.inl (k,false)),hr (.inl (k,true))⟩ hk.1
    · exact second.realizes (a (.inl (k,false)),a (.inl (k,true)))
        (x (.inl (k,false)),x (.inl (k,true)))
        ⟨hr (.inl (k,false)),hr (.inl (k,true))⟩ hk.2
  · exact simultaneous_untouched _ _ _ rfl

theorem overlapping_addresses_rejected {ι κ : Type*} (layout : WriteLayout ι κ)
    {a b : κ} (hab : a ≠ b) (overlap : layout.address a = layout.address b) : False :=
  hab (layout.injective overlap)

end NumericalAdapters.StateUpdateTests

/-- info: 'NumericalAdapters.StateUpdateTests.coupled_matrix_rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.StateUpdateTests.coupled_matrix_rhs

/-- info: 'NumericalAdapters.StateUpdateTests.disjoint_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.StateUpdateTests.disjoint_pairs
