import FP.IEEE.Environment

/-! Explicit flag management and computation use different state transitions.
These laws apply to arbitrary masks and to any result type. -/
namespace FP.IEEE.Env
variable (env : Env) (saved mask : Flags)

theorem groups :
    env.saveAllFlags = env.flags ∧
    (env.raiseFlags mask).mode = env.mode ∧
    (env.lowerFlags mask).mode = env.mode ∧
    (env.restoreFlags saved mask).mode = env.mode ∧
    (env.testFlags mask = true ↔ ∃ e, env.flags e = true ∧ mask e = true) ∧
    (testSavedFlags saved mask = true ↔ ∃ e, saved e = true ∧ mask e = true) ∧
    ∀ e, (env.raiseFlags mask).flags e = (if mask e then true else env.flags e) ∧
      (env.lowerFlags mask).flags e = (if mask e then false else env.flags e) ∧
      (env.restoreFlags saved mask).flags e = (if mask e then saved e else env.flags e) := by
  refine ⟨rfl,rfl,rfl,rfl,Flags.test_iff _ _,Flags.test_iff _ _,fun e => ?_⟩
  cases h : mask e <;> simp [raiseFlags,lowerFlags,restoreFlags,Flags.union,
    Flags.lower,Flags.restore,h]

theorem run_quiet (x : α) : env.run (fun _ => Result.pure x) = (x,env) := by
  simp [run,Result.pure,raiseFlags]

theorem run_indicator (op : RoundingMode → Result α) (e : Exception) :
    (env.run op).2.flags e = true ↔ env.flags e = true ∨ (op env.mode).flags e = true :=
  by simp [run, raiseFlags, Flags.union]

theorem run_pair (op : RoundingMode → Result α) (next : α → RoundingMode → Result β)
    (e : Exception) :
    let r := env.run op
    (r.2.run (next r.1)).2.flags e = true ↔
      env.flags e = true ∨ (op env.mode).flags e = true ∨
        (next (op env.mode).value env.mode).flags e = true := by
  simp only [run_indicator, run_value, run_mode, or_assoc]

/-- Clear only the selected flags before observing a computation. Restoring
the saved mask afterward keeps new flags outside the mask sticky. -/
theorem isolated (op : RoundingMode → Result α) :
    let r := (env.lowerFlags mask).run op
    let after := r.2.restoreFlags env.saveAllFlags mask
    r.1 = (op env.mode).value ∧ after.mode = env.mode ∧
    (r.2.testFlags mask = true ↔ ∃ e, (op env.mode).flags e = true ∧ mask e = true) ∧
    ∀ e, after.flags e = true ↔
      env.flags e = true ∨ (mask e = false ∧ (op env.mode).flags e = true) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · simp only [testFlags, Flags.test_iff, run_indicator]
    apply exists_congr
    intro e
    cases h : mask e <;> simp [lowerFlags, Flags.lower,h]
  · intro e
    cases h : mask e <;>
      simp [restoreFlags, Flags.restore, h, run_indicator, lowerFlags, Flags.lower, saveAllFlags]

end FP.IEEE.Env
