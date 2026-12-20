import NumericalAdapters.FirstStop

namespace NumericalAdapters.FirstStop.Tests
open scoped Classical

-- A generic convergence-test consumer applies existing operation and decision
-- providers to the rounded trajectory, then extracts firstness from the search.
theorem convergence {W V : Type*} {rep : W → V → Prop}
    {execute : ℕ → W → W} {step : ℕ → V → V} {og : ℕ → V → Prop}
    (arithmetic : ∀ k a s, rep a s → og k s → rep (execute k a) (step k s))
    {a : W} {s : V} (initial : rep a s) (n : ℕ)
    (operations : ∀ k, k<n → og k (Schedule.recurrence step s k))
    {probe : W → Option Bool} {predicate dg : V → Prop}
    (decision : Decisions.On rep probe predicate dg)
    (decisions : Guards (fun k => predicate (Schedule.recurrence step s k))
      (fun k => k≤n ∧ dg (Schedule.recurrence step s k)) 0 n)
    (k : ℕ) (stopped : scan (fun j => probe (Schedule.recurrence execute a j)) 0 n = .ok (some k)) :
    k≤n ∧ predicate (Schedule.recurrence step s k) ∧
      ∀ j, j<k → ¬predicate (Schedule.recurrence step s j) := by
  rw [recurrence_transfer arithmetic initial n (fun j hj _ => operations j hj) decision decisions] at stopped
  obtain ⟨_,hk,hp,hfirst⟩ := (stopped_iff _ _ _ _).mp stopped
  exact ⟨by omega,hp,fun j hj => hfirst j (Nat.zero_le _) hj⟩

-- An independent exact-breakdown consumer reuses stop_iff at the computed state.
theorem exact_breakdown {W : Type*} {rep : W → ℝ → Prop}
    {execute : ℕ → W → W} {step : ℕ → ℝ → ℝ}
    (arithmetic : ∀ k a s, rep a s → rep (execute k a) (step k s))
    {a : W} {s : ℝ} (initial : rep a s) (k : ℕ)
    {probe : W → Option Bool}
    (decision : Decisions.On rep probe (fun x => x=0) (fun _ => True)) :
    probe (Schedule.recurrence execute a k) = some true ↔ Schedule.recurrence step s k = 0 :=
  recurrence_stop_iff (operationGuard := fun _ _ => True)
    (fun k a s ha _ => arithmetic k a s ha) initial k (fun _ _ => trivial) decision trivial

private def state (k : ℕ) : ℕ := Schedule.recurrence (fun _ x => x-1) 3 k
private def closed (k : ℕ) : Option Bool := some (decide (state k ≤ 1))
private def strict (k : ℕ) : Option Bool := some (decide (state k < 1))

-- Stopping at the initial stage requires no recurrence update.
example : scan (fun _ => some true) 0 0 = .ok (some 0) := rfl
example : scan (fun _ => some false) 0 0 = .ok none := rfl
-- Closed threshold stops at the interior stage; strict threshold waits.
example : scan closed 0 3 = .ok (some 2) := by decide +kernel
example : scan strict 0 3 = .ok (some 3) := by decide +kernel
-- The final endpoint is included even when it is the first success.
example : scan closed 0 2 = .ok (some 2) := by decide +kernel
example : scan strict 0 2 = .ok none := by decide +kernel
-- Unknown decisions abort at their own stage, without pretending exhaustion.
example : scan (fun k => if k=1 then none else some false) 0 3 = .error 1 := by decide +kernel

example : model (fun k => k=2) 0 3 = .ok (some 2) := by
  apply (stopped_iff _ _ _ _).mpr
  exact ⟨by omega,by omega,rfl,by omega⟩
example : model (fun k => k=4) 0 3 = .ok none := by
  apply (exhausted_iff _ _ _).mpr
  omega

-- Guards forbid a zero-state update, but the search stops before that update.
example :
    scan (fun k => some (decide (Schedule.recurrence (fun _ x : ℕ => x-1) 2 k = 0))) 0 4 =
      model (fun k => Schedule.recurrence (fun _ x : ℕ => x-1) 2 k = 0) 0 4 := by
  apply recurrence_transfer (rep := Eq) (operationGuard := fun _ x => x≠0)
    (fun _ a s hs _ => by subst a; rfl) (rfl : (2:ℕ)=2) 4
    (probe := fun x : ℕ => some (decide (x=0)))
    (predicate := fun x => x=0) (decisionGuard := fun _ => True)
  · intro k _ prior
    exact prior k le_rfl
  · constructor
    intro a s ha _
    subst a
    by_cases hs : s=0 <;> simp [hs]
  · apply guards_of_bounds
    intro k _ hk
    exact ⟨by omega,trivial⟩

example : ¬ (∀ k, k<4 → Schedule.recurrence (fun _ x : ℕ => x-1) 2 k ≠ 0) := by
  intro h
  exact h 2 (by omega) rfl

end NumericalAdapters.FirstStop.Tests

/-- info: 'NumericalAdapters.FirstStop.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstStop.transfer

/-- info: 'NumericalAdapters.FirstStop.stopped_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstStop.stopped_iff

/-- info: 'NumericalAdapters.FirstStop.exhausted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstStop.exhausted_iff

/-- info: 'NumericalAdapters.FirstStop.recurrence_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstStop.recurrence_transfer

/-- info: 'NumericalAdapters.FirstStop.recurrence_stop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstStop.recurrence_stop_iff

/-- info: 'NumericalAdapters.FirstStop.guards_with_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstStop.guards_with_prefix
