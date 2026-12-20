import NumericalAdapters.Replay

namespace NumericalAdapters.Replay.Tests
open scoped Classical
noncomputable section

private def twoStep (label : Bool) (s : ℤ) : ℤ := if label then s+1 else s-1

private def twoBranch (s : ℤ) :
    Derivation twoStep (fun _ _ => True) (fun _ : Unit => fun x => 0≤x)
      (fun _ _ => True) (fun _ : Unit => fun _ => True) s (if 0≤s then s+1 else s-1) () := by
  by_cases hs : 0≤s
  · simpa only [if_pos hs] using
      (Derivation.branch () true trivial (by simp [hs])
        (Derivation.advance true trivial (Derivation.halt (s+1) () trivial)))
  · simpa only [if_neg hs] using
      (Derivation.branch () false trivial (by simp [hs])
        (Derivation.advance false trivial (Derivation.halt (s-1) () trivial)))

-- Two visited-branch variants share one local-rule replay theorem.
theorem two_branch_consumer {W : Type*} {rep : W → ℤ → Prop}
    (run : Bool → W → W) (probe : W → Option Bool)
    (operation : ∀ l a x, rep a x → rep (run l a) (twoStep l x))
    (decision : Decisions.On rep probe (fun x => 0≤x) (fun _ => True))
    {a : W} {s : ℤ} (initial : rep a s) :
    ∃ e, replay run (fun _ : Unit => probe) (fun _ : Unit => id) (twoBranch s) a = some e ∧
      List.Forall₂ rep e.states (states (twoBranch s)) ∧
      e.branches = branches (twoBranch s) ∧ rep e.output (if 0≤s then s+1 else s-1) :=
  realizes (fun l a x ha _ => operation l a x ha) (fun _ => decision)
    (fun _ _ _ ha _ => ha) (twoBranch s) initial

inductive Exit where
  | breakdown
  | complete
  deriving DecidableEq

private def inverseWitness (inv : ℝ → ℝ) (safe : ℝ → Prop) (x : ℝ)
    (admissible : x≠0 → safe x) :
    Derivation (fun _ : Unit => inv) (fun _ y => y≠0 ∧ safe y)
      (fun _ : Unit => fun y => y=0) (fun _ _ => True) (fun _ : Exit => fun _ => True)
      x (if x=0 then x else inv x) (if x=0 then .breakdown else .complete) := by
  by_cases hx : x=0
  · simpa only [if_pos hx] using
      (Derivation.branch () true trivial (by simp [hx]) (Derivation.halt x Exit.breakdown trivial))
  · simpa only [if_neg hx] using
      (Derivation.branch () false trivial (by simp [hx])
        (Derivation.advance () ⟨hx,admissible hx⟩ (Derivation.halt (inv x) Exit.complete trivial)))

-- The safe reciprocal/normalization rule is requested only in the nonzero
-- branch. The returned status and value, and every stored state, are derived.
theorem early_exit_consumer {W : Type*} {rep : W → ℝ → Prop}
    (run : W → W) (probe : W → Option Bool) (inv : ℝ → ℝ) (safe : ℝ → Prop)
    (operation : ∀ a x, rep a x → x≠0 → safe x → rep (run a) (inv x))
    (decision : Decisions.On rep probe (fun x => x=0) (fun _ => True))
    {a : W} {x : ℝ} (initial : rep a x) (admissible : x≠0 → safe x) :
    ∃ e, replay (fun _ : Unit => run) (fun _ : Unit => probe)
        (fun t a => (t,a)) (inverseWitness inv safe x admissible) a = some e ∧
      List.Forall₂ rep e.states (states (inverseWitness inv safe x admissible)) ∧
      e.branches = branches (inverseWitness inv safe x admissible) ∧
      e.output.1 = (if x=0 then Exit.breakdown else Exit.complete) ∧
      rep e.output.2 (if x=0 then x else inv x) :=
  realizes (outRep := fun (a : Exit × W) (v : Exit × ℝ) => a.1=v.1 ∧ rep a.2 v.2)
    (result := fun t x => (t,x))
    (fun _ a x ha hg => operation a x ha hg.1 hg.2) (fun _ => decision)
    (fun _ _ _ ha _ => ⟨rfl,ha⟩) (inverseWitness inv safe x admissible) initial

-- A zero-state breakdown needs no admissible arithmetic update at all.
example : ∃ w : Derivation (fun _ : Unit => fun x : ℝ => 1/x) (fun _ _ => False)
    (fun _ : Unit => fun x => x=0) (fun _ _ => True) (fun _ : Exit => fun _ => True)
    0 0 Exit.breakdown, True := by
  exact ⟨.branch () true trivial (by simp) (.halt 0 Exit.breakdown trivial),trivial⟩

-- A mismatching stored branch or unordered comparison cannot be replayed as if
-- the chosen branch had occurred.
example : replay twoStep (fun _ : Unit => fun _ => some false)
    (fun _ : Unit => id) (twoBranch 1) 1 = none := by
  norm_num [twoBranch,replay]
example : replay twoStep (fun _ : Unit => fun _ => none)
    (fun _ : Unit => id) (twoBranch 1) 1 = none := by
  norm_num [twoBranch,replay]

end
end NumericalAdapters.Replay.Tests

/-- info: 'NumericalAdapters.Replay.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Replay.realizes

/-- info: 'NumericalAdapters.Replay.Tests.two_branch_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Replay.Tests.two_branch_consumer

/-- info: 'NumericalAdapters.Replay.Tests.early_exit_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Replay.Tests.early_exit_consumer
