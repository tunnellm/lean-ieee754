import NumericalAdapters.Normality
import FP.Range.Affine

/-! Sufficient lower-range certificates for the same two-round affine schedule.
These test exact rounding inputs, and include exact zero. Failure is inconclusive. -/
namespace FP.Range

theorem checkRelativeRound_sound (F : IEEE.Format) {I J : Interval} {x : ℝ}
    (hx : I.Contains x)
    (hc : checkRelativeRound (.ofFormat F) ((2 : ℚ) ^ F.emin) I = some J) :
    F.Safe x ∧ J.Contains (F.roundFinite x) := by
  unfold checkRelativeRound at hc
  split_ifs at hc with hz h
  · have hJ : Interval.zero = J := Option.some.inj hc
    subst J
    have hl : (I.lo : ℝ) = 0 := by exact_mod_cast hz.1
    have hh : (I.hi : ℝ) = 0 := by exact_mod_cast hz.2
    have hx0 : x = 0 := by linarith [hx.1, hx.2]
    subst x
    exact ⟨Or.inl rfl, by simpa using Interval.contains_zero⟩
  · have hl := checkZeroOrNormal_sound hx h
    obtain ⟨hu, hv⟩ := checkRound_sound F hx hc
    refine ⟨?_, hv⟩
    rcases hl with hz | hn
    · exact Or.inl hz
    · exact Or.inr ⟨by simpa [IEEE.Format.minNormal] using hn, hu⟩

def checkAffineRelative (p : Params) (minNormal : ℚ) (A B C : Interval) : Option Interval := do
  let P ← checkRelativeRound p minNormal (A.mul B)
  checkRelativeRound p minNormal (P.add C)

def AffineSafe (F : IEEE.Format) (t : ℝ × ℝ × ℝ) : Prop :=
  F.Safe (t.1 * t.2.1) ∧ F.Safe (F.roundFinite (t.1 * t.2.1) + t.2.2)

theorem checkAffineRelative_sound (F : IEEE.Format)
    {A B C I : Interval} {x y z : ℝ}
    (hx : A.Contains x) (hy : B.Contains y) (hz : C.Contains z)
    (hc : checkAffineRelative (.ofFormat F) ((2 : ℚ) ^ F.emin) A B C = some I) :
    AffineSafe F (x, y, z) ∧ I.Contains (affineRounded F (x, y, z)) := by
  unfold checkAffineRelative at hc
  cases hP : checkRelativeRound (.ofFormat F) ((2 : ℚ) ^ F.emin) (A.mul B) with
  | none => simp [hP] at hc
  | some P =>
    have hC : checkRelativeRound (.ofFormat F) ((2 : ℚ) ^ F.emin) (P.add C) =
        some I := by simpa [hP] using hc
    obtain ⟨hp, hvp⟩ := checkRelativeRound_sound F (Interval.contains_mul hx hy) hP
    obtain ⟨ha, hva⟩ := checkRelativeRound_sound F (Interval.contains_add hvp hz) hC
    exact ⟨⟨hp, ha⟩, hva⟩

end FP.Range
