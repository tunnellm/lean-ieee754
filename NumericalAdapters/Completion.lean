import NumericalAdapters.Profiles

/-! Complete a guarded rounding contract with exact real arithmetic outside its
proved domain. The completion is an analysis model; only the agreement theorems
transfer it to an actual operation. Exact subnormal cases may supply agreement
without a normal-range condition. -/
noncomputable section
namespace NumericalAdapters.Completion
open NumericalAdapters Error Profiles
universe u

def relativeCompletion {ι : Type u} (spec rounded : ι → ℝ)
    (guard : ι → Prop) (i : ι) : ℝ := by
  classical
  exact if guard i then rounded i else spec i

theorem relativeCompletion_error {ι : Type u} {spec rounded : ι → ℝ}
    {guard : ι → Prop} {budget : ι → ℝ}
    (h : RelativeProfile spec rounded guard budget)
    (hb : ∀ i, 0 ≤ budget i) (i : ι) :
    Error.RelativeError (budget i) (spec i) (relativeCompletion spec rounded guard i) := by
  classical
  by_cases hi : guard i
  · simpa [relativeCompletion, hi] using h.bound i hi
  · exact ⟨0, by simpa using hb i, by simp [relativeCompletion, hi]⟩

/-- A supplied inverse law extends at its own budget. It is not obtained by
converting the forward law, whose generic inverse budget is larger. -/
theorem relativeCompletion_inverse {ι : Type u} {spec rounded : ι → ℝ}
    {guard : ι → Prop} {budget : ι → ℝ}
    (h : InverseProfile spec rounded guard budget)
    (hb : ∀ i, 0 ≤ budget i) (i : ι) :
    InverseRelativeError (budget i) (spec i) (relativeCompletion spec rounded guard i) := by
  classical
  by_cases hi : guard i
  · simpa [relativeCompletion,hi] using h.bound i hi
  · exact ⟨0,by simpa using hb i,by simp [relativeCompletion,hi]⟩

theorem relativeCompletion_agrees {ι : Type u} {spec rounded : ι → ℝ}
    {guard : ι → Prop} {i : ι} (h : guard i ∨ rounded i = spec i) :
    relativeCompletion spec rounded guard i = rounded i := by
  classical
  by_cases hi : guard i
  · simp [relativeCompletion, hi]
  · rcases h with h | he
    · contradiction
    · simpa [relativeCompletion, hi] using he.symm

theorem OperationRealizesOn.relativeCompletion {ι : Type u} {α : Type*}
    {execute : ι → α} {decode : α → Option ℝ} {spec rounded : ι → ℝ}
    {guard traceGuard : ι → Prop}
    (hreal : NumericalAdapters.OperationRealizesOn execute decode rounded traceGuard)
    (hc : ∀ i, traceGuard i → guard i ∨ rounded i = spec i) :
    NumericalAdapters.OperationRealizesOn execute decode
      (relativeCompletion spec rounded guard) traceGuard :=
  ⟨fun i hi => (hreal.value i hi).trans
    (congrArg some (relativeCompletion_agrees (hc i hi)).symm)⟩

def zeroLeftAddition (rounded : ℝ → ℝ → ℝ) (guard : ℝ → ℝ → Prop)
    (x y : ℝ) : ℝ := by
  classical
  exact if x = 0 then y else relativeCompletion
    (fun p : ℝ × ℝ => p.1 + p.2) (fun p => rounded p.1 p.2)
    (fun p => guard p.1 p.2) (x, y)

theorem zeroLeftAddition_zero (rounded : ℝ → ℝ → ℝ)
    (guard : ℝ → ℝ → Prop) (y : ℝ) : zeroLeftAddition rounded guard 0 y = y := by
  classical
  simp [zeroLeftAddition]

theorem zeroLeftAddition_error {rounded : ℝ → ℝ → ℝ}
    {guard : ℝ → ℝ → Prop} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ x y, guard x y → Error.RelativeError u (x + y) (rounded x y))
    (x y : ℝ) : Error.RelativeError u (x + y) (zeroLeftAddition rounded guard x y) := by
  classical
  by_cases hx : x = 0
  · subst x
    exact ⟨0, by simpa using hu, by simp [zeroLeftAddition]⟩
  · simp only [zeroLeftAddition, if_neg hx]
    exact relativeCompletion_error ⟨fun p hp => h p.1 p.2 hp⟩ (fun _ => hu) (x, y)

theorem zeroLeftAddition_inverse {rounded : ℝ → ℝ → ℝ}
    {guard : ℝ → ℝ → Prop} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ x y, guard x y → InverseRelativeError u (x+y) (rounded x y))
    (x y : ℝ) : InverseRelativeError u (x+y) (zeroLeftAddition rounded guard x y) := by
  classical
  by_cases hx : x = 0
  · subst x
    exact ⟨0,by simpa using hu,by simp [zeroLeftAddition]⟩
  · simp only [zeroLeftAddition,if_neg hx]
    exact relativeCompletion_inverse ⟨fun p hp => h p.1 p.2 hp⟩ (fun _ => hu) (x,y)

theorem zeroLeftAddition_agrees {rounded : ℝ → ℝ → ℝ}
    {guard : ℝ → ℝ → Prop} {x y : ℝ}
    (hz : x = 0 → rounded x y = y)
    (h : guard x y ∨ rounded x y = x + y) :
    zeroLeftAddition rounded guard x y = rounded x y := by
  classical
  by_cases hx : x = 0
  · simpa [zeroLeftAddition, hx] using (hz hx).symm
  · simp only [zeroLeftAddition, if_neg hx]
    exact relativeCompletion_agrees h

end NumericalAdapters.Completion
