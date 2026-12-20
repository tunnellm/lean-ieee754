import NumericalAdapters.RangeInvariants

/-! Bounded single-rounding affine execution and independent evidence branches. -/
noncomputable section
namespace NumericalAdapters.RangeInvariantTests
open Error Profiles Normality LowerRange Schedule RangeInvariants

theorem affine_recurrence {α : Type*} (decode : α → Option ℝ)
    (run : ℕ → α → α) (round : ℕ → ℝ → ℝ)
    {m threshold u eta : ℝ} (hm : 0 < m) (ht : 5*m < threshold)
    (hu : 0 ≤ u) (hu1 : u ≤ 1/10) (he : 0 ≤ eta) (he1 : eta ≤ m/10)
    (herror : ∀ k x, RoundingInput m threshold x → MixedError u eta x (round k x))
    (hr : ∀ k a s, decode a = some s → RoundingInput m threshold (s/2+2*m) →
      decode (run k a) = some (round k (s/2+2*m)))
    {initial : α} {s : ℝ} (hd : decode initial = some s) (hs : m ≤ s ∧ s ≤ 6*m) (n : ℕ) :
    decode (recurrence run initial n) =
        some (recurrence (fun k s => round k (s/2+2*m)) s n) ∧
    (m ≤ recurrence (fun k s => round k (s/2+2*m)) s n ∧
      recurrence (fun k s => round k (s/2+2*m)) s n ≤ 6*m) ∧
    (∀ k, k < n →
      RoundingInput m threshold
        ((recurrence (fun k s => round k (s/2+2*m)) s k)/2+2*m) ∧
      NormalStorage m decode (run k (recurrence run initial k))) := by
  apply recurrence_evidence (P := fun _ s => m ≤ s ∧ s ≤ 6*m)
    m threshold n hd hs _ hr
  intro k s hk hs
  have hz : 0 < s/2+2*m := by linarith [hs.1]
  have guard : RoundingInput m threshold (s/2+2*m) := by
    refine Or.inr ⟨?_, ?_⟩
    · rw [abs_of_pos hz]; linarith [hs.1]
    · rw [abs_of_pos hz]; linarith [hs.2]
  obtain ⟨hg, hl, hh⟩ := affine_preserve hm ht hu hu1 he he1 hs (herror k _ guard)
  exact ⟨hg, Or.inr (by rw [abs_of_nonneg (hm.le.trans hl)]; exact hl), hl, hh⟩

/-- A destination margin can be proved separately from the storage decoder. -/
theorem affine_storage {α : Type*} {decode : α → Option ℝ} {a : α}
    {m u eta s y : ℝ} (hm : 0 < m) (hu : 0 ≤ u) (hu1 : u ≤ 1/10)
    (he1 : eta ≤ m/10) (hs : m ≤ s)
    (hd : decode a = some y) (herr : MixedError u eta (s/2+2*m) y) :
    NormalStorage m decode a := by
  apply normal_storage_of_lower (inputMinimum := 5*m/2)
    hd (by linarith) herr
  · intro hz
    linarith [hs]
  · intro _
    rw [abs_of_pos (show 0 < s/2+2*m by linarith)]
    linarith
  · have hc : (1-u)*(5*m/2) ≥ (9/10)*(5*m/2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

theorem exact_subnormal_and_zero_profile :
    RelativeProfile (fun x : ℝ => x) (fun x => x) (fun _ => True) (fun _ => 0) := by
  apply profile_of_input_or_exact 1 2 (fun _ _ => le_rfl)
  · constructor
    intro i hi
    exact exact_relative le_rfl rfl
  · intro i hi
    exact Or.inr rfl

theorem exact_subnormal_branch :
    RelativeError 0 (1/4 : ℝ) (1/4) ∧ ¬ RoundingInput 1 2 (1/4) :=
  ⟨exact_subnormal_and_zero_profile.bound _ trivial, by norm_num [RoundingInput]⟩

theorem exact_cancellation_branch : RoundingInput 1 2 (1-1 : ℝ) ∧
    RelativeError 0 (1-1 : ℝ) 0 :=
  ⟨Or.inl (by ring), exact_relative le_rfl (by norm_num [ExactError])⟩

/-- Normal stored operands alone do not give a nonzero lower subtraction margin. -/
theorem normal_operands_cancellation_gap :
    (1 : ℝ) ≤ |1| ∧ (1 : ℝ) ≤ |5/4| ∧
      (1 - 5/4 : ℝ) ≠ 0 ∧ ¬ RoundingInput 1 2 (1-5/4) := by
  norm_num [RoundingInput]

/-- Normal operand magnitudes need not keep their product normal. -/
theorem normal_operands_small_product :
    (1/2 : ℝ) ≤ |1/2| ∧ (1/2 : ℝ) ≤ |1/2| ∧
      ¬ RoundingInput (1/2) 2 ((1/2)*(1/2)) := by
  norm_num [RoundingInput]

end NumericalAdapters.RangeInvariantTests

/-- info: 'NumericalAdapters.RangeInvariants.profile_of_input_or_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.RangeInvariants.profile_of_input_or_exact

/-- info: 'NumericalAdapters.RangeInvariants.recurrence_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.RangeInvariants.recurrence_evidence

/-- info: 'NumericalAdapters.RangeInvariants.affine_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.RangeInvariants.affine_preserve

/-- info: 'NumericalAdapters.LowerRange.normal_storage_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.LowerRange.normal_storage_of_lower

/-- info: 'NumericalAdapters.RangeInvariantTests.affine_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.RangeInvariantTests.affine_recurrence

/-- info: 'NumericalAdapters.RangeInvariantTests.affine_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.RangeInvariantTests.affine_storage

/-- info: 'NumericalAdapters.RangeInvariantTests.exact_subnormal_and_zero_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.RangeInvariantTests.exact_subnormal_and_zero_profile

/-- info: 'NumericalAdapters.RangeInvariantTests.exact_subnormal_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.RangeInvariantTests.exact_subnormal_branch

/-- info: 'NumericalAdapters.RangeInvariantTests.exact_cancellation_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.RangeInvariantTests.exact_cancellation_branch

/-- info: 'NumericalAdapters.RangeInvariantTests.normal_operands_cancellation_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.RangeInvariantTests.normal_operands_cancellation_gap

/-- info: 'NumericalAdapters.RangeInvariantTests.normal_operands_small_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.RangeInvariantTests.normal_operands_small_product
