import NumericalAdapters.FusedHorner
import NumericalAdapters.Range

/-! Rational interval certificates for a ternary FMA provider. The exact
interval encloses `s * x + c`, with one rounding allowance for the fused
result. The fold feeds that rounded interval into the next site. A failed
check means the supplied intervals did not certify the execution. -/
namespace NumericalAdapters.FusedRange
open FP.Range NumericalAdapters.Error NumericalAdapters.Profiles NumericalAdapters.Providers
open NumericalAdapters.HornerAnalysis (majorant polynomial)

/-- Check the exact fused expression and inflate its interval once. -/
def checkStep (p : Params) (S X C : Interval) : Option Interval :=
  checkRound p (S.fma X C)

/-- Start with the leading coefficient interval `S`. Visit the trailing
coefficient intervals in the order used by `FusedHorner.rounded`. -/
def checkFold (p : Params) (X S : Interval) (coeffs : List Interval) : Option Interval :=
  Range.checkFold (fun acc coeff => checkStep p acc X coeff) S coeffs

theorem checkStep_sound {p : Params} {model : ℝ × ℝ × ℝ → ℝ} {guard : ℝ × ℝ × ℝ → Prop}
    (hu : 0 ≤ p.u)
    (mixed : MixedProfile Spec.fma model guard (fun _ => (p.u : ℝ)) (fun _ => (p.ε : ℝ)))
    (cover : ∀ i, |Spec.fma i| < (p.threshold : ℝ) → guard i)
    {S X C J : Interval} {s x c : ℝ}
    (hs : S.Contains s) (hx : X.Contains x) (hc : C.Contains c)
    (checked : checkStep p S X C = some J) :
    guard (s, x, c) ∧ J.Contains (model (s, x, c)) := by
  have hf : (S.fma X C).Contains (Spec.fma (s, x, c)) := Interval.contains_fma hs hx hc
  have hround : checkRound p (S.fma X C) = some J := checked
  have hlt : |Spec.fma (s, x, c)| < (p.threshold : ℝ) := by
    unfold checkRound at hround
    split_ifs at hround with hr
    exact (Interval.abs_le_radius hf).trans_lt (by exact_mod_cast hr.2)
  have hg := cover (s, x, c) hlt
  exact ⟨hg, (checkRound_of_bound hu (mixed.bound _ hg) hf hround).2⟩

/-- A successful check supplies the computed site guards for
`FusedHorner.mixed_execution_gamma` and encloses the final modeled result.
The provider's guarded mixed profile and threshold coverage are hypotheses. -/
theorem checkFold_sound {p : Params} {model : ℝ × ℝ × ℝ → ℝ} {guard : ℝ × ℝ × ℝ → Prop}
    (hu : 0 ≤ p.u)
    (mixed : MixedProfile Spec.fma model guard (fun _ => (p.u : ℝ)) (fun _ => (p.ε : ℝ)))
    (cover : ∀ i, |Spec.fma i| < (p.threshold : ℝ) → guard i)
    {X S J : Interval} {x s : ℝ} {coeffs : List Interval} {cs : List ℝ}
    (hx : X.Contains x) (hs : S.Contains s)
    (hcoeffs : List.Forall₂ Interval.Contains coeffs cs)
    (checked : checkFold p X S coeffs = some J) :
    FusedHorner.sites model guard x s cs ∧ J.Contains (FusedHorner.rounded model x s cs) := by
  induction hcoeffs generalizing S s with
  | nil =>
      have hSJ : S = J := Option.some.inj checked
      subst J
      exact ⟨trivial, hs⟩
  | @cons C c coeffs cs hc htail ih =>
      cases hstep : checkStep p S X C with
      | none => simp [checkFold, Range.checkFold, hstep] at checked
      | some next =>
          have hcheck : checkFold p X next coeffs = some J := by
            simpa [checkFold, Range.checkFold, hstep] using checked
          obtain ⟨hg, hnext⟩ := checkStep_sound hu mixed cover hs hx hc hstep
          obtain ⟨hguards, hout⟩ := ih hnext hcheck
          exact ⟨⟨hg, hguards⟩, hout⟩

/-- A successful certificate supplies the visited guards for the provider's
execution. The decoded result lies in the final interval and satisfies the
mixed Horner error bound under the gamma size condition. -/
theorem checked_execution_gamma {F : Type*} {decode : F → Option ℝ} (fma : Ternary decode)
    {p : Params} (hu : 0 ≤ p.u)
    (mixed : MixedProfile Spec.fma fma.model fma.guard (fun _ => (p.u : ℝ)) (fun _ => (p.ε : ℝ)))
    (cover : ∀ i, |Spec.fma i| < (p.threshold : ℝ) → fma.guard i)
    {t a : F} {words : List F} {x s : ℝ} {cs : List ℝ}
    (ht : decode t = some x) (ha : decode a = some s) (hrep : ListRep decode words cs)
    {X S J : Interval} {coeffs : List Interval}
    (hx : X.Contains x) (hs : S.Contains s)
    (hcoeffs : List.Forall₂ Interval.Contains coeffs cs)
    (checked : checkFold p X S coeffs = some J) (hsize : (cs.length : ℝ) * (p.u : ℝ) < 1) :
    ∃ r, decode (FusedHorner.execution fma t a words) = some r ∧ J.Contains r ∧
      |r - Polynomial.eval x (polynomial s cs)| ≤
        gamma (p.u : ℝ) cs.length * majorant x s cs +
          FusedHorner.residual (p.u : ℝ) (p.ε : ℝ) x cs.length := by
  obtain ⟨hguards, hvalue⟩ := checkFold_sound hu mixed cover hx hs hcoeffs checked
  obtain ⟨r, hr, he⟩ := FusedHorner.mixed_execution_gamma fma
    (by exact_mod_cast hu) mixed ht ha hrep hguards hsize
  have href := FusedHorner.execution_refines fma ht ha hrep hguards
  have heq := Option.some.inj (href.symm.trans hr)
  exact ⟨r, hr, heq ▸ hvalue, he⟩

end NumericalAdapters.FusedRange
