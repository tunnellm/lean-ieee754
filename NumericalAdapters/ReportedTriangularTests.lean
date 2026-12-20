import NumericalAdapters.TriangularAnalysis

namespace NumericalAdapters.ReportedTriangular.Tests
open Providers Profiles Error

private def observe (w : ℕ) : Observation Unit :=
  if w = 9 then .infinity false else .zero (w = 8)

private def decode (w : ℕ) : Option ℝ := (observe w).toReal?

private def reader : Observation.Reader ℕ Unit decode := ⟨observe, fun _ => rfl⟩

private def exactWord (m : Mode) (s : Site n) (args : ℕ × ℕ) : ℕ :=
  match s.2 with
  | .product _ => args.1 * args.2
  | .accumulate _ => args.1 + args.2
  | .subtract => args.1 - args.2
  | .divide => if args.2 = 0 then 9 else if m = .towardNegative then 8 else args.1 / args.2

private def pole (s : Site n) (args : ℕ × ℕ) (f : Signal) : Prop :=
  match s.2 with
  | .product _ => f = .invalid ∧ args = (9, 0)
  | .divide => f = .divideByZero ∧ args.2 = 0
  | _ => False

private instance (s : Site n) (args : ℕ × ℕ) (f : Signal) : Decidable (pole s args f) := by
  obtain ⟨i, stage⟩ := s
  cases stage <;> simp only [pole] <;> infer_instance

private def rule (s : Site n) (m : Mode) : SiteSpec (ℕ × ℕ) ℕ :=
  ⟨fun args w => w = exactWord m s args, fun args _ f => pole s args f⟩

private def supplier (s : Site n) : ReportedOp.Supplier (ℕ × ℕ) ℕ Unit decode (rule s) where
  supports m := m ≠ .nearestAway
  available _ := inferInstance
  supply m _ := ⟨⟨fun args => (exactWord m s args, fun f => decide (pole s args f)), reader⟩,
    fun _ => rfl, fun _ _ => decide_eq_true_iff⟩

private def plan : ModePlan (Site 2) :=
  ModePlan.set (ModePlan.uniform .nearestEven) (0, .divide) .towardNegative

private theorem supported (s : Site 2) : (supplier s).supports (plan s) := by
  change plan s ≠ .nearestAway
  unfold plan ModePlan.set ModePlan.uniform
  split <;> decide +kernel

private def ops := select supplier plan supported

private def matrix (i j : Fin 2) : ℕ :=
  if i = 1 then if j = 0 then 9 else 7 else if j = 0 then 1 else 2

private def runTwo (masking : Masking) (piv : Fin 2 → ℕ) :=
  run ops masking 0 matrix (fun i => if i = 1 then 6 else 7) piv 2

private def pivots (i : Fin 2) : ℕ := if i = 1 then 2 else 1

private def locations (r : ReportedSchedule (Visit 2 ℕ) (Fin 2 → ℕ)) :=
  r.log.sites.map (fun e => e.site.site)

example : locations (runTwo .evaluateZero pivots) =
    [(1, .product 0), (1, .accumulate 0), (1, .product 1), (1, .accumulate 1),
      (1, .subtract), (1, .divide), (0, .product 0), (0, .accumulate 0),
      (0, .product 1), (0, .accumulate 1), (0, .subtract), (0, .divide)] := by
  decide +kernel

example : locations (runTwo .skip pivots) =
    [(1, .subtract), (1, .divide), (0, .product 1), (0, .accumulate 1),
      (0, .subtract), (0, .divide)] := by
  decide +kernel

-- The computed second-row word 3 feeds the first-row product. The divisor
-- is the supplied pivot 2, distinct from the raw matrix diagonal word 7.
example : (runTwo .skip pivots).log.sites.map (fun e =>
    (e.site.operands.1, e.site.operands.2, e.site.word)) =
    [(6, 0, 6), (6, 2, 3), (2, 3, 6), (0, 6, 6), (7, 6, 1), (1, 1, 8)] := by
  decide +kernel

example : Logged.finish (FlagSet.single .underflow) (runTwo .evaluateZero pivots).log .invalid = true ∧
    Logged.finish (FlagSet.single .underflow) (runTwo .skip pivots).log .invalid = false ∧
    Logged.finish (FlagSet.single .underflow) (runTwo .skip pivots).log .underflow = true := by
  decide +kernel

example : (outcome (runTwo .skip pivots) reader FlagSet.clear 0).word = 8 ∧
    (outcome (runTwo .skip pivots) reader FlagSet.clear 0).observed = .zero true := by
  exact ⟨by decide +kernel, rfl⟩

example : (outcome (runTwo .skip (fun _ => 0)) reader FlagSet.clear 0).finiteOnly = none ∧
    (outcome (runTwo .skip (fun _ => 0)) reader FlagSet.clear 0).flags.map (· .divideByZero) = some true := by
  exact ⟨rfl, by decide +kernel⟩

example : (supplier (n := 2) (0, .divide)).lookup .nearestAway = none :=
  ((supplier _).lookup_none _).2 (fun h => h rfl)

private def emptyOps : Operations decode Unit (fun s : Site 0 => rule s .nearestEven) :=
  fun s => s.1.elim0

private def empty := run emptyOps
    .skip 0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) 0

example : Logged.finish (FlagSet.single .overflow) empty.log .overflow = true := by
  decide +kernel

-- A nonzero target diagonal alone cannot certify a zero computed denominator.
example {m : Model 1} {g : Guard 1} (b : Fin 1 → ℝ) :
    ¬ LoopGuards .skip m g (fun _ _ => 1) b (fun _ => 0) :=
  fun h => (completed_guards h 0).2.2.1 rfl

private def bitObservation (w : Bool) : Observation Unit :=
  if w then .normal 1 else .zero false

private def bitDecode (w : Bool) := (bitObservation w).toReal?

private def bitReader : Observation.Reader Bool Unit bitDecode :=
  ⟨bitObservation, fun _ => rfl⟩

private def bitSpec (_ : Site 1) : SiteSpec (Bool × Bool) Bool :=
  ⟨fun args w => w = args.1, fun _ _ _ => False⟩

private def bitOps : Operations bitDecode Unit bitSpec := fun _ =>
  ⟨⟨fun args => (args.1, FlagSet.clear), bitReader⟩, fun _ => rfl, fun _ _ => by simp [bitSpec, FlagSet.clear]⟩

private def bitProfiles : FiniteProfiles bitOps := fun s =>
  ⟨Prod.fst, fun args => target s args = args.1, fun _ _ h _ => h.1⟩

private theorem bitGuards :
    LoopGuards .skip (model bitProfiles) (guard bitProfiles) (fun _ _ => 1) (fun _ => 1) (fun _ => 1) := by
  intro k hk
  have k0 : k = 0 := by omega
  subst k
  have hdot (i : Fin 1) (a b : ℕ → ℝ) : dot .skip (model bitProfiles) 0 i a b 1 = 0 := by
    simp [dot, Schedule.recurrence, dotStep, visits]
  simp only [RowGuards, hdot, guard, model, bitProfiles, target, Spec.sub, Spec.div,
    sub_zero, div_one, and_true, true_and]
  refine ⟨?_, one_ne_zero⟩
  intro j hj hv
  have ji : j = 0 := by omega
  subst j
  simp [visits] at hv

example :
    ∃ x : Fin 1 → ℝ,
      (outcome (run bitOps .skip false (fun _ _ => true) (fun _ => true) (fun _ => true) 1)
        bitReader FlagSet.clear 0).finiteOnly = some (x 0) ∧ (1 : ℝ) * x 0 = 1 := by
  have exactLaw (s : Site 1) :
      RelativeProfile (target s) (model bitProfiles s) (guard bitProfiles s) (fun _ => 0) :=
    ⟨fun args h => by
      change target s args = args.1 at h
      change RelativeError 0 (target s args) args.1
      rw [h]
      simp [RelativeError]⟩
  obtain ⟨x, hx, he⟩ := relative_backward bitProfiles (show bitDecode false = some 0 from rfl)
    .skip bitReader FlagSet.clear (a := fun _ _ => true) (rhs := fun _ => true)
    (fun _ _ => rfl) (fun _ => rfl) (fun i j h => by omega) bitGuards le_rfl exactLaw (by norm_num)
  obtain ⟨dA, db, eq, hA, hb⟩ := he.zero
  have gammaZero : Error.gamma 0 4 = 0 := by norm_num [Error.gamma]
  have dAz : dA 0 0 = 0 := abs_nonpos_iff.mp (by simpa [gammaZero] using hA 0 0)
  have dbz : db 0 = 0 := abs_nonpos_iff.mp (by simpa [gammaZero] using hb 0)
  exact ⟨x, hx 0, by simpa [Fin.sum_univ_one, dAz, dbz] using eq 0⟩

end NumericalAdapters.ReportedTriangular.Tests

/-- info: 'NumericalAdapters.ReportedTriangular.words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedTriangular.words

/-- info: 'NumericalAdapters.ReportedTriangular.order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedTriangular.order

/-- info: 'NumericalAdapters.ReportedTriangular.reports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedTriangular.reports

/-- info: 'NumericalAdapters.ReportedTriangular.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedTriangular.transfer

/-- info: 'NumericalAdapters.ReportedTriangular.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedTriangular.residual

/-- info: 'NumericalAdapters.ReportedTriangular.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedTriangular.backward

/-- info: 'NumericalAdapters.ReportedTriangular.relative_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedTriangular.relative_backward
