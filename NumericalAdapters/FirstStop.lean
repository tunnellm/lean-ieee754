import NumericalAdapters.Schedule

/-! Inclusive bounded first-stop search over a supplied computed trajectory.
A fuel of n probes stages start through start+n, stopping at the first true
predicate. `ok none` means exhaustion; `error k` is an unordered decision at k.
The trajectory and its rounding schedule are supplied separately. -/
namespace NumericalAdapters.FirstStop
open scoped Classical

/-- Short circuit: no later probe is issued after true or unordered. -/
def scan (probe : ℕ → Option Bool) (start : ℕ) : ℕ → Except ℕ (Option ℕ)
  | 0 => match probe start with
    | none => .error start
    | some true => .ok (some start)
    | some false => .ok none
  | fuel+1 => match probe start with
    | none => .error start
    | some true => .ok (some start)
    | some false => scan probe (start+1) fuel

noncomputable def model (predicate : ℕ → Prop) (start fuel : ℕ) : Except ℕ (Option ℕ) :=
  scan (fun k => some (decide (predicate k))) start fuel

/-- Only the decisions on the traversed prefix require guards. -/
def Guards (predicate guard : ℕ → Prop) (start : ℕ) : ℕ → Prop
  | 0 => guard start
  | fuel+1 => guard start ∧ (¬predicate start → Guards predicate guard (start+1) fuel)

theorem guards_of_bounds {predicate guard : ℕ → Prop} (start fuel : ℕ)
    (h : ∀ k, start ≤ k → k ≤ start+fuel → guard k) : Guards predicate guard start fuel := by
  induction fuel generalizing start with
  | zero => exact h start le_rfl (by omega)
  | succ fuel ih => exact ⟨h start le_rfl (by omega),fun _ => ih _ (fun k hk he => h k (by omega) (by omega))⟩

/-- The search itself supplies the no-earlier-stop invariant. -/
theorem guards_with_prefix {predicate guard : ℕ → Prop} (start fuel : ℕ)
    (prior : ∀ j, j<start → ¬predicate j) (hg : Guards predicate guard start fuel) :
    Guards predicate (fun k => (∀ j, j<k → ¬predicate j) ∧ guard k) start fuel := by
  induction fuel generalizing start with
  | zero => exact ⟨prior,hg⟩
  | succ fuel ih =>
    refine ⟨⟨prior,hg.1⟩,fun hp => ih _ ?_ (hg.2 hp)⟩
    intro j hj
    by_cases he : j=start
    · simpa only [he] using hp
    · exact prior j (by omega)

theorem transfer {probe : ℕ → Option Bool} {predicate guard : ℕ → Prop}
    (agree : ∀ k, guard k → probe k = some (decide (predicate k)))
    (start fuel : ℕ) (hg : Guards predicate guard start fuel) :
    scan probe start fuel = model predicate start fuel := by
  induction fuel generalizing start with
  | zero => simp only [scan,model,agree start hg]
  | succ fuel ih =>
    have h := agree start hg.1
    by_cases hp : predicate start
    · simp [scan,model,h,hp]
    · have hd : decide (predicate start) = false := by simp [hp]
      simpa only [scan,model,h,hd] using ih (start+1) (hg.2 hp)

/-- A successful stop is the first satisfying stage in the inclusive interval. -/
theorem stopped_iff (predicate : ℕ → Prop) (start fuel k : ℕ) :
    model predicate start fuel = .ok (some k) ↔
      start ≤ k ∧ k ≤ start+fuel ∧ predicate k ∧
        ∀ j, start ≤ j → j < k → ¬predicate j := by
  induction fuel generalizing start with
  | zero =>
    by_cases hp : predicate start
    · simp only [model,scan,hp,decide_true,Except.ok.injEq,Option.some.injEq]
      constructor
      · intro hk; subst k; exact ⟨le_rfl,by omega,hp,by omega⟩
      · rintro ⟨hl,hu,_,_⟩; omega
    · simp only [model,scan,hp,decide_false]
      constructor
      · intro he; cases he
      · rintro ⟨hl,hu,hk,_⟩
        have he : k=start := by omega
        subst k
        exact (hp hk).elim
  | succ fuel ih =>
    by_cases hp : predicate start
    · simp only [model,scan,hp,decide_true,Except.ok.injEq,Option.some.injEq]
      constructor
      · intro hk; subst k; exact ⟨le_rfl,by omega,hp,by omega⟩
      · rintro ⟨hl,_,_,hfirst⟩
        have he : k=start := by by_contra hne; exact hfirst start le_rfl (by omega) hp
        omega
    · have hrec : model predicate start (fuel+1) = model predicate (start+1) fuel := by simp [model,scan,hp]
      rw [hrec,ih]
      constructor
      · rintro ⟨hl,hu,hk,hfirst⟩
        refine ⟨by omega,by omega,hk,?_⟩
        intro j hj hjk
        by_cases he : j=start
        · simpa only [he] using hp
        · exact hfirst j (by omega) hjk
      · rintro ⟨hl,hu,hk,hfirst⟩
        have he : k ≠ start := by intro he; subst k; exact hp hk
        exact ⟨by omega,by omega,hk,fun j hj hjk => hfirst j (by omega) hjk⟩

theorem exhausted_iff (predicate : ℕ → Prop) (start fuel : ℕ) :
    model predicate start fuel = .ok none ↔
      ∀ k, start ≤ k → k ≤ start+fuel → ¬predicate k := by
  induction fuel generalizing start with
  | zero =>
    by_cases hp : predicate start
    · simp only [model,scan,hp,decide_true]
      constructor
      · intro he; cases he
      · intro h; exact (h start le_rfl (by omega) hp).elim
    · simp only [model,scan,hp,decide_false]
      constructor
      · intro _ k hl hu
        have he : k=start := by omega
        simpa only [he] using hp
      · intro _; trivial
  | succ fuel ih =>
    by_cases hp : predicate start
    · simp only [model,scan,hp,decide_true]
      constructor
      · intro he; cases he
      · intro h; exact (h start le_rfl (by omega) hp).elim
    · have hrec : model predicate start (fuel+1) = model predicate (start+1) fuel := by simp [model,scan,hp]
      rw [hrec,ih]
      constructor
      · intro h k hl hu
        by_cases he : k=start
        · simpa only [he] using hp
        · exact h k (by omega) (by omega)
      · intro h k hl hu; exact h k (by omega) (by omega)

/-- A represented recurrence supplies decision agreement at computed states.
Arithmetic guards are required only before the first stop; decision guards only at
probed states. No exact-arithmetic state is substituted for a rounded one. -/
theorem recurrence_transfer {W V : Type*} {rep : W → V → Prop}
    {execute : ℕ → W → W} {step : ℕ → V → V} {operationGuard : ℕ → V → Prop}
    (arithmetic : ∀ k a s, rep a s → operationGuard k s → rep (execute k a) (step k s))
    {a : W} {s : V} (initial : rep a s) (n : ℕ)
    {probe : W → Option Bool} {predicate decisionGuard : V → Prop}
    (operations : ∀ k, k < n → (∀ j, j≤k → ¬predicate (Schedule.recurrence step s j)) →
      operationGuard k (Schedule.recurrence step s k))
    (decision : Decisions.On rep probe predicate decisionGuard)
    (decisions : Guards (fun k => predicate (Schedule.recurrence step s k))
      (fun k => k ≤ n ∧ decisionGuard (Schedule.recurrence step s k)) 0 n) :
    scan (fun k => probe (Schedule.recurrence execute a k)) 0 n =
      model (fun k => predicate (Schedule.recurrence step s k)) 0 n := by
  have hg := guards_with_prefix 0 n (by omega) decisions
  apply transfer (guard := fun k => (∀ j, j<k → ¬predicate (Schedule.recurrence step s j)) ∧
    k ≤ n ∧ decisionGuard (Schedule.recurrence step s k)) _ 0 n hg
  intro k hk
  exact decision.value _ _
    (Schedule.recurrence_transfer arithmetic initial k
      (fun j hj => operations j (by omega) (fun l hl => hk.1 l (by omega)))) hk.2.2

theorem recurrence_stop_iff {W V : Type*} {rep : W → V → Prop}
    {execute : ℕ → W → W} {step : ℕ → V → V} {operationGuard : ℕ → V → Prop}
    (arithmetic : ∀ k a s, rep a s → operationGuard k s → rep (execute k a) (step k s))
    {a : W} {s : V} (initial : rep a s) (k : ℕ)
    (operations : ∀ j, j < k → operationGuard j (Schedule.recurrence step s j))
    {probe : W → Option Bool} {predicate decisionGuard : V → Prop}
    (decision : Decisions.On rep probe predicate decisionGuard)
    (hd : decisionGuard (Schedule.recurrence step s k)) :
    probe (Schedule.recurrence execute a k) = some true ↔ predicate (Schedule.recurrence step s k) :=
  decision.stop_iff (Schedule.recurrence_transfer arithmetic initial k operations) hd

end NumericalAdapters.FirstStop
