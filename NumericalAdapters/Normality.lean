import NumericalAdapters.NormalityCore
import NumericalAdapters.Range
import NumericalAdapters.Nearest

/-! Distinct exact-input, finite-storage, nonzero-flush and flag certificates.
Reuse the original zero-or-normal interval check; exact subnormals may use
a stronger operation-specific representability profile. -/
namespace FP.Range

def checkZeroOrNormal (minNormal : ℚ) (I : Interval) : Bool :=
  decide ((I.lo = 0 ∧ I.hi = 0) ∨ minNormal ≤ I.lo ∨ I.hi ≤ -minNormal)

theorem checkZeroOrNormal_sound {minNormal : ℚ} {I : Interval} {x : ℝ}
    (hx : I.Contains x) (hc : checkZeroOrNormal minNormal I = true) :
    x = 0 ∨ (minNormal : ℝ) ≤ |x| := by
  have h : (I.lo = 0 ∧ I.hi = 0) ∨ minNormal ≤ I.lo ∨ I.hi ≤ -minNormal :=
    of_decide_eq_true hc
  rcases h with h | h | h
  · left
    have hl : (I.lo : ℝ) = 0 := by exact_mod_cast h.1
    have hh : (I.hi : ℝ) = 0 := by exact_mod_cast h.2
    linarith [hx.1, hx.2]
  · right
    have hn : (minNormal : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast h
    exact (hn.trans hx.1).trans (le_abs_self x)
  · right
    have hn : (I.hi : ℝ) ≤ -(minNormal : ℝ) := by exact_mod_cast h
    have hh : (minNormal : ℝ) ≤ -x := by linarith [hx.2]
    exact hh.trans (neg_le_abs x)

def checkRelativeRound (p : Params) (minNormal : ℚ) (I : Interval) : Option Interval :=
  if I.lo = 0 ∧ I.hi = 0 then some .zero
  else if checkZeroOrNormal minNormal I then checkRound p I else none

end FP.Range

noncomputable section
namespace NumericalAdapters.Normality
open FP.Range Profiles

def checkStorage (minimum : ℚ) (I : Interval) : Bool := checkZeroOrNormal minimum I

theorem checkStorage_sound {α : Type*} {minimum : ℚ} {I : Interval}
    {decode : α → Option ℝ} {a : α} {y : ℝ}
    (hd : decode a = some y) (hy : I.Contains y)
    (hc : checkStorage minimum I = true) : NormalStorage (minimum : ℝ) decode a :=
  ⟨y, hd, checkZeroOrNormal_sound hy hc⟩

theorem checkRoundingInput_sound {p : Params} {minimum : ℚ} {round : ℝ → ℝ}
    (hu : 0 ≤ p.u)
    (he : ∀ x, |x| < (p.threshold : ℝ) →
      |round x - x| ≤ (p.u : ℝ) * |x| + (p.ε : ℝ))
    (hz : round 0 = 0)
    {I J : Interval} {x : ℝ} (hx : I.Contains x)
    (hc : checkRelativeRound p minimum I = some J) :
    RoundingInput (minimum : ℝ) (p.threshold : ℝ) x ∧ J.Contains (round x) := by
  unfold checkRelativeRound at hc
  split_ifs at hc with hzero hnormal
  · have hj : Interval.zero = J := Option.some.inj hc
    subst J
    have hl : (I.lo : ℝ) = 0 := by exact_mod_cast hzero.1
    have hh : (I.hi : ℝ) = 0 := by exact_mod_cast hzero.2
    have heq : x = 0 := by linarith [hx.1, hx.2]
    subst x
    exact ⟨Or.inl rfl, by simpa [hz] using Interval.contains_zero⟩
  · obtain ⟨hr, hv⟩ := checkRound_of_error hu he hx hc
    rcases checkZeroOrNormal_sound hx hnormal with hzero | hlower
    · exact ⟨Or.inl hzero, hv⟩
    · exact ⟨Or.inr ⟨hlower, hr⟩, hv⟩

/-- Preserve each operation's supplied sharp budget. Exact representable
subnormal results are an alternative to the normal-input branch. -/
theorem relative_of_input_or_exact {ι : Type*} {S : ℝ → Prop}
    {spec model : ι → ℝ} {guard certified : ι → Prop} {budget : ι → ℝ}
    (minimum threshold : ℝ)
    (hn : OperationErrorOn spec model guard (fun _ x y => Nearest S x y))
    (hb : ∀ i, certified i → 0 ≤ budget i)
    (he : RelativeProfile spec model
      (fun i => guard i ∧ RoundingInput minimum threshold (spec i)) budget)
    (hc : ∀ i, certified i → guard i ∧
      (RoundingInput minimum threshold (spec i) ∨ S (spec i))) :
    RelativeProfile spec model certified budget := by
  constructor
  intro i hi
  obtain ⟨hg, hs⟩ := hc i hi
  rcases hs with hs | hm
  · exact he.bound i ⟨hg, hs⟩
  · exact exact_relative (hb i hi) ((hn.bound i hg).eq_self hm)


end NumericalAdapters.Normality
