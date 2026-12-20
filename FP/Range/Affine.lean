import FP.Range.Interval

/-! Two-round affine steps and their finite vector certificates.
The product is rounded before addition. The underlying interval checker keeps its
additive underflow term, and rejection is inconclusive. -/
namespace FP.Range

def checkAffine (p : Params) (A B C : Interval) : Option Interval := do
  let P ← checkRound p (A.mul B)
  checkRound p (P.add C)

noncomputable def affineRounded (F : IEEE.Format) (t : ℝ × ℝ × ℝ) : ℝ :=
  F.roundFinite (F.roundFinite (t.1 * t.2.1) + t.2.2)

def AffineDomain (F : IEEE.Format) (t : ℝ × ℝ × ℝ) : Prop :=
  |t.1 * t.2.1| < F.overflowThreshold ∧
    |F.roundFinite (t.1 * t.2.1) + t.2.2| < F.overflowThreshold

theorem checkAffine_sound (F : IEEE.Format) {A B C I : Interval} {x y z : ℝ}
    (hx : A.Contains x) (hy : B.Contains y) (hz : C.Contains z)
    (hc : checkAffine (.ofFormat F) A B C = some I) :
    AffineDomain F (x, y, z) ∧ I.Contains (affineRounded F (x, y, z)) := by
  unfold checkAffine at hc
  cases hP : checkRound (.ofFormat F) (A.mul B) with
  | none => simp [hP] at hc
  | some P =>
    have hC : checkRound (.ofFormat F) (P.add C) = some I := by simpa [hP] using hc
    obtain ⟨hp, hvp⟩ := checkRound_sound F (Interval.contains_mul hx hy) hP
    obtain ⟨ha, hva⟩ := checkRound_sound F (Interval.contains_add hvp hz) hC
    exact ⟨⟨hp, ha⟩, hva⟩

def AffineInputs (b : Interval × Interval × Interval) (t : ℝ × ℝ × ℝ) : Prop :=
  b.1.Contains t.1 ∧ b.2.1.Contains t.2.1 ∧ b.2.2.Contains t.2.2

/-- Independent vector entries, each following the same two-round schedule. -/
def checkAffineVector (p : Params) :
    List (Interval × Interval × Interval) → Option (List Interval)
  | [] => some []
  | b :: bs => do
    let I ← checkAffine p b.1 b.2.1 b.2.2
    let Is ← checkAffineVector p bs
    pure (I :: Is)

theorem checkAffineVector_sound (F : IEEE.Format)
    {bs : List (Interval × Interval × Interval)} {xs : List (ℝ × ℝ × ℝ)}
    (hinputs : List.Forall₂ AffineInputs bs xs) {Is : List Interval}
    (hc : checkAffineVector (.ofFormat F) bs = some Is) :
    (∀ t ∈ xs, AffineDomain F t) ∧
      List.Forall₂ (fun I t => I.Contains (affineRounded F t)) Is xs := by
  induction hinputs generalizing Is with
  | nil =>
    have hIs : [] = Is := Option.some.inj hc
    subst Is
    exact ⟨by simp, .nil⟩
  | @cons b x bs xs hbx htail ih =>
    simp only [checkAffineVector] at hc
    cases hI : checkAffine (.ofFormat F) b.1 b.2.1 b.2.2 with
    | none => simp [hI] at hc
    | some I =>
      cases hIs : checkAffineVector (.ofFormat F) bs with
      | none => simp [hI, hIs] at hc
      | some Js =>
        have heq : I :: Js = Is := by simpa [hI, hIs] using hc
        subst Is
        obtain ⟨hhead, hvalue⟩ := checkAffine_sound F hbx.1 hbx.2.1 hbx.2.2 hI
        obtain ⟨hsites, hvalues⟩ := ih hIs
        refine ⟨?_, .cons hvalue hvalues⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hhead
        · exact hsites t ht

end FP.Range
