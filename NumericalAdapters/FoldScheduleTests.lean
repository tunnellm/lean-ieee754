import NumericalAdapters.Schedule
import Mathlib.Tactic

/-! Neutral consumers deriving site guards from quantitative invariants. -/
noncomputable section
namespace NumericalAdapters.FoldScheduleTests
open Schedule

/-- Two separately supplied chunks execute in order and share the computed boundary state. -/
theorem chunked_accumulation {α : Type*}
    (decode : α → Option ℝ) (run : α → ℝ → α) (step : ℝ → ℝ → ℝ)
    (n : ℕ) (initial : α) (xs ys : List ℝ)
    (hlen : (xs ++ ys).length ≤ n)
    (hin : ∀ b ∈ xs ++ ys, 0 ≤ b ∧ b ≤ 1)
    (hinit : decode initial = some 0)
    (hstep : ∀ s b, 0 ≤ s → 0 ≤ b → b ≤ 1 → 0 ≤ step s b ∧ step s b ≤ s + 1)
    (hr : ∀ a s b, decode a = some s → 0 ≤ s ∧ s ≤ (n : ℝ) →
      decode (run a b) = some (step s b)) :
    decode (ys.foldl run (xs.foldl run initial)) =
        some (ys.foldl step (xs.foldl step 0)) ∧
    0 ≤ ys.foldl step (xs.foldl step 0) ∧
      ys.foldl step (xs.foldl step 0) ≤ ((xs ++ ys).length : ℝ) := by
  have hp : ∀ k s b, k < n → (0 ≤ b ∧ b ≤ 1) → (0 ≤ s ∧ s ≤ (k : ℝ)) →
      (0 ≤ s ∧ s ≤ (n : ℝ)) ∧ (0 ≤ step s b ∧ step s b ≤ ((k + 1 : ℕ) : ℝ)) := by
    intro k s b hk hb hs
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt hk
    obtain ⟨hl, hu⟩ := hstep s b hs.1 hb.1 hb.2
    refine ⟨⟨hs.1, hs.2.trans hkn⟩, hl, ?_⟩
    push_cast
    linarith
  obtain ⟨hg, hout⟩ := foldGuards_of_bounded_invariant
    (P := fun k s => 0 ≤ s ∧ s ≤ (k : ℝ))
    (guard := fun s _ => 0 ≤ s ∧ s ≤ (n : ℝ)) hp hin
    (n := 0) (s := 0) (by simpa using hlen) (by simp)
  obtain ⟨hx, hy⟩ := (foldGuards_append step _ 0 xs ys).mp hg
  have aligned : ∀ bs : List ℝ, List.Forall₂ (fun b c => b = c) bs bs := by
    intro bs
    induction bs with
    | nil => exact .nil
    | cons b bs ih => exact .cons rfl ih
  have transfer : ∀ {a s bs}, decode a = some s →
      FoldGuards step (fun s _ => 0 ≤ s ∧ s ≤ (n : ℝ)) s bs →
      decode (bs.foldl run a) = some (bs.foldl step s) := by
    intro a s bs ha hs
    exact foldl_transfer (rep := fun a s => decode a = some s)
      (inputRep := fun b c : ℝ => b = c)
      (fun a s b c ha he hg => by subst c; exact hr a s b ha hg)
      (aligned bs) ha hs
  refine ⟨transfer (transfer hinit hx) hy, ?_⟩
  simpa only [Nat.zero_add, List.foldl_append] using hout

/-- A rounded recurrence stays in a bounded box, which discharges execution guards. -/
theorem bounded_recurrence {α : Type*}
    (decode : α → Option ℝ) (run : ℕ → α → α) (step : ℕ → ℝ → ℝ)
    (n : ℕ) (initial : α) (hinit : decode initial = some 0)
    (hstep : ∀ k s, k < n → 0 ≤ s → s ≤ (k : ℝ) →
      0 ≤ step k s ∧ step k s ≤ s + 1)
    (hr : ∀ k a s, decode a = some s → 0 ≤ s ∧ s ≤ (n : ℝ) →
      decode (run k a) = some (step k s)) :
    decode (recurrence run initial n) = some (recurrence step 0 n) ∧
      0 ≤ recurrence step 0 n ∧ recurrence step 0 n ≤ (n : ℝ) := by
  apply recurrence_transfer_of_invariant
    (rep := fun a s => decode a = some s)
    (guard := fun _ s => 0 ≤ s ∧ s ≤ (n : ℝ))
    (P := fun k s => 0 ≤ s ∧ s ≤ (k : ℝ))
    hr hinit n (by simp)
  intro k s hk hs
  have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt hk
  obtain ⟨hl, hu⟩ := hstep k s hk hs.1 hs.2
  refine ⟨⟨hs.1, hs.2.trans hkn⟩, hl, ?_⟩
  push_cast
  linarith

end NumericalAdapters.FoldScheduleTests

/-- info: 'NumericalAdapters.foldGuards_implication' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.foldGuards_implication

/-- info: 'NumericalAdapters.foldGuards_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.foldGuards_append

/-- info: 'NumericalAdapters.foldGuards_of_bounded_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.foldGuards_of_bounded_invariant

/-- info: 'NumericalAdapters.Schedule.recurrence_guards_of_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Schedule.recurrence_guards_of_invariant

/-- info: 'NumericalAdapters.Schedule.recurrence_transfer_of_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Schedule.recurrence_transfer_of_invariant

/-- info: 'NumericalAdapters.FoldScheduleTests.chunked_accumulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FoldScheduleTests.chunked_accumulation

/-- info: 'NumericalAdapters.FoldScheduleTests.bounded_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FoldScheduleTests.bounded_recurrence
