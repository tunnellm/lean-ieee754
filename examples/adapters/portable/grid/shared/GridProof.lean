import NumericalAdapters.RichProviders
import NumericalAdapters.ModeSelection
import Grid
import NumericalAdapters.FusedRange
import NumericalAdapters.Postprocess

/-! The same generic interval and error theorems used by floating-point
clients also apply to a rational accumulator rounded down at each step. -/
noncomputable section
namespace Grid
open NumericalAdapters Providers FP.Range HornerAnalysis

/-- For |x| ≤ 2, evaluate the polynomial with leading coefficient 1
and trailing coefficients 1/2 and -1 on the integer grid. -/
theorem evaluate (x : ℚ) (hx : |(x : ℝ)| ≤ 2) :
    ∃ r, decode (FusedHorner.execution step x 1 [1/2, -1]) = some r ∧
      (⟨-9, 7⟩ : Interval).Contains r ∧
      |r - Polynomial.eval (x : ℝ) (polynomial 1 [1/2, -1])| ≤ |(x : ℝ)| + 1 := by
  let X := Interval.symmetric 2
  let S : Interval := ⟨1, 1⟩
  let C : List Interval := [⟨1/2, 1/2⟩, ⟨-1, -1⟩]
  have cert : FusedRange.checkFold params X S C = some ⟨-9, 7⟩ := by decide +kernel
  have hc : List.Forall₂ Interval.Contains C [1/2, -1] :=
    .cons (by norm_num [Interval.Contains]) (.cons (by norm_num [Interval.Contains]) .nil)
  have hrep : ListRep decode [1/2, -1] [1/2, -1] :=
    .cons (by norm_num [ScalarRep, decode]) (.cons (by norm_num [ScalarRep, decode]) .nil)
  obtain ⟨r, hr, hi, he⟩ := FusedRange.checked_execution_gamma step
    (p := params) (by decide +kernel) fused_law (fun _ h => h)
    (t := x) (a := 1) (x := (x : ℝ)) (s := 1) rfl (by norm_num [decode]) hrep
    (Interval.contains_symmetric (by simpa using hx)) (by norm_num [S, Interval.Contains])
    hc cert (by norm_num [params])
  refine ⟨r, hr, hi, he.trans ?_⟩
  norm_num [params, Error.gamma, FusedHorner.residual, Error.geomWeight, Finset.sum_range_succ]
  exact le_of_eq (add_comm _ _)

/-- A stored rational fused result feeds an integer output. The two
rounding allowances contribute 1/2 and 1 respectively. -/
theorem scaled (i : ℚ × ℚ × ℚ)
    (hg : step.guard (i.1, i.2.1, i.2.2))
    (hout : output.guard (step.model (i.1, i.2.1, i.2.2))) :
    |(scale (fused i) : ℝ) - (1/2 * Spec.fma (i.1, i.2.1, i.2.2) + 1/4)| ≤ 3/2 := by
  let z : ℝ × ℝ × ℝ := (i.1, i.2.1, i.2.2)
  have hrep : TripleRep decode i z := ⟨rfl, rfl, rfl⟩
  have law := Postprocess.affine_mixed step output (1/2) (1/4) fused_law scale_law
    (by norm_num [params]) (fun _ _ => le_rfl)
  obtain ⟨y, hy, he⟩ := (Postprocess.compose step output).transfer law hrep ⟨hg, hout⟩
  change some (scale (fused i) : ℝ) = some y at hy
  rw [← Option.some.inj hy] at he
  norm_num [params, Error.MixedError, z] at he
  exact he

end Grid

/-- info: 'Grid.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Grid.evaluate

/-- info: 'Grid.scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Grid.scaled

namespace Grid.Capabilities
open NumericalAdapters Providers
noncomputable section

/-- This grid has one zero and no distinguished subnormal band. -/
def reader : Observation.Reader ℚ Unit decode where
  read x := if x = 0 then .zero false else .normal x
  agrees x := by
    by_cases h : x = 0 <;> simp [h, Observation.toReal?, decode]

def floorOnly : ModeProvider (fun _ => RichBinding (TripleRep decode) decode Unit) :=
  ⟨fun m => m = .towardNegative, fun _ => inferInstance, fun _ _ => step.withReader reader⟩

example : floorOnly.lookup .nearestEven = none := (floorOnly.lookup_none _).mpr (by intro h; cases h)

theorem richFloor (s : ℚ × ℚ × ℚ) :
    let p := floorOnly.supply .towardNegative rfl
    (p.apply s).word = fused s ∧ (p.apply s).flags = none ∧
      (p.apply s).finiteOnly = decode (step.run s) :=
  ⟨rfl, rfl, RichBinding.projection (step.withReader reader) s⟩

example : (step.withReader reader).finiteOnly = step := rfl

/-- A second supplier preserves a missing input but exposes no payload or
flag information. Its raw optional value survives composition. -/
def limited : RichOp (Option ℚ) (Option ℚ) Unit (fun w => w.bind decode) where
  run w := (w, none)
  reader :=
    { read := fun w => match w with
        | none => .nan false false ()
        | some q => reader.read q
      agrees := by
        intro w
        cases w with
        | none => rfl
        | some q => exact reader.agrees q }

example : (limited.apply none).observed = .nan false false () ∧
    (limited.apply none).flags = none ∧ limited.finiteOnly none = none := ⟨rfl,rfl,rfl⟩

theorem pass (s : ℚ × ℚ × ℚ) :
    (limited.apply (some ((step.withReader reader).apply s).word)).finiteOnly =
      decode (fused s) := limited.projection _

end
end Grid.Capabilities

/-- info: 'Grid.Capabilities.richFloor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Grid.Capabilities.richFloor

/-- info: 'Grid.Capabilities.pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Grid.Capabilities.pass
