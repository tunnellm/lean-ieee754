import NumericalAdapters.Division
import NumericalAdapters.SquareRoot
import NumericalAdapters.ComputedError
import NumericalAdapters.Casts

noncomputable section
namespace NumericalAdapters.TransportTests
open Error Profiles

/-- Both cast guards are checked, including the second at the computed first result. -/
theorem two_casts {A B C : Type*}
    {da : A → Option ℝ} {db : B → Option ℝ} {dc : C → Option ℝ}
    {ab : A → B} {bc : B → C} {first second : ℝ → ℝ}
    {g1 g2 : ℝ → Prop} {u1 e1 u2 e2 : ℝ}
    (h1 : Casts.RealizesOn da db ab first g1)
    (h2 : Casts.RealizesOn db dc bc second g2)
    (p1 : MixedProfile id first g1 (fun _ => u1) (fun _ => e1))
    (p2 : MixedProfile id second g2 (fun _ => u2) (fun _ => e2))
    (hu2 : 0 ≤ u2) {a : A} {x : ℝ} (ha : da a = some x)
    (hg : g1 x ∧ g2 (first x)) :
    ∃ y, dc (bc (ab a)) = some y ∧
      MixedError (u1+u2+u1*u2) ((1+u2)*e1+e2) x y :=
  (h1.compose h2).mixed (Casts.mixed_profile_compose hu2 p1 p2) ha hg

/-- The supplied square-root error yields the actual divisor's positive margin. -/
theorem normalization {x s mu u : ℝ} (hu : u < 1) (hm : 0 < mu)
    (hx : mu^2 ≤ x) (hs : RelativeError u (Real.sqrt x) s)
    {word : Type*} {decode : word → Option ℝ} {run : ℝ × ℝ → word}
    {round : ℝ → ℝ} {site : ℝ → Prop} {v eta a : ℝ}
    (hr : OperationRealizesOn run decode (fun i => round (Division.exact i))
      (Division.guard site))
    (he : MixedProfile id round site (fun _ => v) (fun _ => eta))
    (hg : site (a/s)) :
    (1-u)*mu ≤ s ∧ ∃ y, decode (run (a,s)) = some y ∧ MixedError v eta (a/s) y := by
  obtain ⟨hl,hpos⟩ := SquareRoot.normalization_denominator_of_sq hu hm hx hs
  exact ⟨hl, Division.execution_mixed hr he ⟨ne_of_gt hpos,hg⟩⟩

theorem computed_budget {u x y : ℝ} (hu : 0 ≤ u) (hsmall : u < 1)
    (h : RelativeError u x y) (hx : x ≠ 0) :
    y ≠ 0 ∧ ComputedError.ratio x y ≤ u/(1-u) :=
  ComputedError.forward_to_ratio hu hsmall h hx

example : RelativeError (1/2) 1 (1/2) ∧ ¬ InverseRelativeError (1/2) 1 (1/2) := by
  constructor
  · exact ⟨-1/2, by norm_num, by norm_num⟩
  · intro h
    have hb := relative_abs_bound h
    norm_num at hb

end NumericalAdapters.TransportTests

/-- info: 'NumericalAdapters.TransportTests.two_casts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.TransportTests.two_casts

/-- info: 'NumericalAdapters.TransportTests.normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.TransportTests.normalization

/-- info: 'NumericalAdapters.TransportTests.computed_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.TransportTests.computed_budget
