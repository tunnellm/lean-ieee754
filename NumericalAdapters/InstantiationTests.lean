import NumericalAdapters.Instantiation
import NumericalAdapters.HornerExecution

noncomputable section
namespace NumericalAdapters.InstantiationTests
open Instantiation Error Profiles HornerAnalysis

/-- Apply the existing guarded mixed-error analysis, then its execution interpretation. -/
theorem local_horner {F : Type*} {exec : ScalarExecution F} {m : ScalarModel}
    {g : ScalarGuards} {u ea em : ℝ} (hu : 0 ≤ u)
    (hr : RealizesOn exec m g) (he : MixedContracts m g u ea u em)
    {t a : F} {x s : ℝ} {cs : List F} {bs : List ℝ}
    (ht : exec.decode t = some x) (ha : exec.decode a = some s)
    (hc : ListRep exec.decode cs bs) (hg : sites m g x s bs)
    (hsize : ((2*bs.length : ℕ) : ℝ)*u < 1) :
    ∃ r, exec.decode (execution exec t a cs) = some r ∧
      |r-exactValue x s bs| ≤ gamma u (2*bs.length)*majorant x s bs + residual u ea em x bs.length :=
  transfer_theorem (fun m (_ : Unit) => rounded m x s bs)
    (fun _ => execution exec t a cs) (ScalarRep exec.decode)
    (fun m => MixedContracts m g u ea u em) (fun m _ => sites m g x s bs)
    (fun _ r => |r-exactValue x s bs| ≤
      gamma u (2*bs.length)*majorant x s bs + residual u ea em x bs.length)
    (fun m laws _ guards => mixed_gamma_bound hu laws x s bs guards hsize)
    m he (fun _ guards => execution_refines hr ht ha hc guards) () hg

def roundModel (round : ℝ → ℝ) : ScalarModel where
  add := fun x y => round (x+y)
  mul := fun x y => round (x*y)

def roundGuards (guard : ℝ → Prop) : ScalarGuards where
  add := fun x y => guard (x+y)
  mul := fun x y => guard (x*y)

/-- Representative legacy interface with an unconditional rounding premise.
Its analysis is the original `HornerAnalysis.relative_gamma_bound`. -/
theorem legacy_global_horner {round : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (globalLaw : ∀ z, RelativeError u z (round z)) (x s : ℝ) (bs : List ℝ)
    (hsize : ((2*bs.length : ℕ) : ℝ)*u < 1) :
    |rounded (roundModel round) x s bs-exactValue x s bs| ≤
      gamma u (2*bs.length)*majorant x s bs := by
  let g : ScalarGuards := ⟨fun _ _ => True,fun _ _ => True⟩
  have laws : RelativeContracts (roundModel round) g u u :=
    ⟨fun x y _ => globalLaw (x+y),fun x y _ => globalLaw (x*y)⟩
  have allSites : ∀ s (bs : List ℝ), sites (roundModel round) g x s bs := by
    intro s bs
    induction bs generalizing s with
    | nil => trivial
    | cons c bs ih => exact ⟨⟨trivial,trivial⟩,ih _⟩
  exact relative_gamma_bound hu laws x s bs (allSites s bs) hsize

/-- Global selected-model agreement is retained explicitly. Guarded native
agreement is then proved at each visited addition and multiplication. -/
theorem selected_global_horner {F : Type*} {exec : ScalarExecution F}
    {raw selected : ℝ → ℝ} {guard : ℝ → Prop} {u : ℝ} (hu : 0 ≤ u)
    (law : RelativeProfile id raw guard (fun _ => u))
    (selection : selected = Completion.relativeCompletion id raw guard)
    (hr : RealizesOn exec (roundModel raw) (roundGuards guard))
    {t a : F} {x s : ℝ} {cs : List F} {bs : List ℝ}
    (ht : exec.decode t = some x) (ha : exec.decode a = some s)
    (hc : ListRep exec.decode cs bs)
    (hg : sites (roundModel selected) (roundGuards guard) x s bs)
    (hsize : ((2*bs.length : ℕ) : ℝ)*u < 1) :
    ∃ r, exec.decode (execution exec t a cs) = some r ∧
      |r-exactValue x s bs| ≤ gamma u (2*bs.length)*majorant x s bs := by
  obtain ⟨globalLaw,agree⟩ := selected_completion law hu selection
  have selectedRealizes : RealizesOn exec (roundModel selected) (roundGuards guard) := by
    constructor
    · intro a b x y ha hb hg
      change exec.decode (exec.add a b) = some (selected (x+y))
      rw [agree (x+y) (Or.inl hg)]
      exact hr.add a b x y ha hb hg
    · intro a b x y ha hb hg
      change exec.decode (exec.mul a b) = some (selected (x*y))
      rw [agree (x*y) (Or.inl hg)]
      exact hr.mul a b x y ha hb hg
  exact transfer_theorem (fun round (_ : Unit) => rounded (roundModel round) x s bs)
    (fun _ => execution exec t a cs) (ScalarRep exec.decode)
    (fun round => ∀ z, RelativeError u z (round z))
    (fun round _ => sites (roundModel round) (roundGuards guard) x s bs)
    (fun _ r => |r-exactValue x s bs| ≤ gamma u (2*bs.length)*majorant x s bs)
    (fun _ laws _ _ => legacy_global_horner hu laws x s bs hsize)
    selected globalLaw (fun _ guards => execution_refines selectedRealizes ht ha hc guards) () hg

example : (fun _ : ℝ => (0 : ℝ)) ≠
    Completion.relativeCompletion id (fun _ : ℝ => 0) (fun _ => False) := by
  intro h
  have atOne := congrFun h 1
  norm_num [Completion.relativeCompletion] at atOne

/-- An independent consumer can complete both independently supplied contracts
at the same sites without changing either nominal budget. -/
theorem forward_and_inverse_completion {raw : ℝ → ℝ → ℝ}
    {guard : ℝ → ℝ → Prop} {u : ℝ} (hu : 0 ≤ u)
    (hf : ∀ x y, guard x y → RelativeError u (x+y) (raw x y))
    (hi : ∀ x y, guard x y → InverseRelativeError u (x+y) (raw x y)) :
    ∀ x y, RelativeError u (x+y) (Completion.zeroLeftAddition raw guard x y) ∧
      InverseRelativeError u (x+y) (Completion.zeroLeftAddition raw guard x y) :=
  fun x y => ⟨Completion.zeroLeftAddition_error hu hf x y,
    Completion.zeroLeftAddition_inverse hu hi x y⟩

theorem nominal_strictly_smaller {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    u < u/(1-u) := by
  apply (lt_div_iff₀ (sub_pos.mpr hu1)).mpr
  nlinarith [sq_pos_of_pos hu]

example : RelativeError (1/2 : ℝ) 1 (1/2) ∧ ¬ InverseRelativeError (1/2 : ℝ) 1 (1/2) := by
  constructor
  · exact ⟨-1/2,by norm_num,by norm_num⟩
  · rintro ⟨d,hd,he⟩
    have h := (abs_le.mp hd).2
    nlinarith

end NumericalAdapters.InstantiationTests

/-- info: 'NumericalAdapters.Instantiation.transfer_theorem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Instantiation.transfer_theorem

/-- info: 'NumericalAdapters.InstantiationTests.local_horner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.InstantiationTests.local_horner

/-- info: 'NumericalAdapters.InstantiationTests.selected_global_horner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.InstantiationTests.selected_global_horner

/-- info: 'NumericalAdapters.InstantiationTests.forward_and_inverse_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.InstantiationTests.forward_and_inverse_completion
