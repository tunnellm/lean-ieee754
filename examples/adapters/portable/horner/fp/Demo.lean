import FPFormatBounds
import HornerProof
import FPAdapter

noncomputable section
namespace PortableHornerFP
open NumericalAdapters NumericalAdapters.Error NumericalAdapters.HornerAnalysis
open FP.IEEE FPBackend

theorem mixedBox (F : Format) (hmax : 20 < F.overflowThreshold) :
    PortableHorner.GuardBox (noOverflowGuards F) := by
  constructor
  · intro s x hslo hshi hx
    change |s*x| < F.overflowThreshold
    have sx0 : 0 ≤ s*x := by
      apply mul_nonneg (by linarith)
      rcases hx with rfl | hx; norm_num; linarith [hx.1]
    rw [abs_of_nonneg sx0]
    have hx1 : x ≤ 1 := by rcases hx with rfl | hx; norm_num; exact hx.2
    nlinarith
  · intro p c hp hphi hc
    change |p+c| < F.overflowThreshold
    rw [abs_of_nonneg (by linarith [hc.1] : 0 ≤ p+c)]
    linarith [hc.2]

theorem relativeBox (F : Format) (hmin : F.minNormal ≤ 1/4)
    (hmax : 20 < F.overflowThreshold) :
    PortableHorner.GuardBox (safeGuards F) := by
  constructor
  · intro s x hslo hshi hx
    change F.Safe (s*x)
    rcases hx with rfl | ⟨hxlo,hxhi⟩
    · exact Or.inl (by ring)
    · right
      rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
      constructor <;> nlinarith
  · intro p c hp hphi hc
    change F.Safe (p+c)
    right
    rw [abs_of_nonneg (by linarith [hc.1] : 0 ≤ p+c)]
    constructor <;> linarith [hc.1,hc.2]

theorem mixed (I : Interchange) [I.Valid]
    (hcap : I.format.unitRoundoff ≤ 1/1000)
    (hecap : I.format.minSubnormal/2 ≤ 1/1000)
    (hmax : 20 < I.format.overflowThreshold)
    {t a : I.Word} {x s : ℝ} {cs : List I.Word} {bs : List ℝ}
    (ht : I.decode? t = some x) (ha : I.decode? a = some s)
    (hc : ListRep I.decode? cs bs) (hx : PortableHorner.Argument x)
    (hs : PortableHorner.Coefficient s) (hb : ∀ b ∈ bs, PortableHorner.Coefficient b)
    (hlen : bs.length ≤ 5) (hsize : ((2*bs.length : ℕ) : ℝ)*I.format.unitRoundoff < 1) :
    ∃ r, I.decode? (execution (nearestEvenExecution I) t a cs) = some r ∧
      |r-Polynomial.eval x (polynomial s bs)| ≤
        gamma I.format.unitRoundoff (2*bs.length)*majorant x s bs +
          residual I.format.unitRoundoff (I.format.minSubnormal/2) (I.format.minSubnormal/2) x bs.length :=
  PortableHorner.mixed_execution I.format.unitRoundoff_pos.le hcap hecap
    (nearestEven_realizes I) (nearestEven_mixed_contracts I.format) (mixedBox _ hmax)
    ht ha hc hx hs hb hlen hsize

theorem relative (I : Interchange) [I.Valid]
    (hcap : I.format.unitRoundoff ≤ 1/1000) (hmin : I.format.minNormal ≤ 1/4)
    (hmax : 20 < I.format.overflowThreshold)
    {t a : I.Word} {x s : ℝ} {cs : List I.Word} {bs : List ℝ}
    (ht : I.decode? t = some x) (ha : I.decode? a = some s)
    (hc : ListRep I.decode? cs bs) (hx : PortableHorner.Argument x)
    (hs : PortableHorner.Coefficient s) (hb : ∀ b ∈ bs, PortableHorner.Coefficient b)
    (hlen : bs.length ≤ 5) (hsize : ((2*bs.length : ℕ) : ℝ)*I.format.unitRoundoff < 1) :
    ∃ r, I.decode? (execution (nearestEvenExecution I) t a cs) = some r ∧
      |r-Polynomial.eval x (polynomial s bs)| ≤
        gamma I.format.unitRoundoff (2*bs.length)*majorant x s bs :=
  PortableHorner.relative_execution I.format.unitRoundoff_pos.le hcap
    (nearestEven_relative_realizes I) (nearestEven_relative_contracts I.format) (relativeBox _ hmin hmax)
    ht ha hc hx hs hb hlen hsize

theorem margin_relative (I : Interchange) [I.Valid] {margin : ℝ}
    (hm : 0 < margin) (hmcap : margin ≤ 1/4)
    (hcap : I.format.unitRoundoff ≤ 1/1000)
    (hecap : I.format.minSubnormal/2 ≤ 1/1000)
    (hmax : 20 < I.format.overflowThreshold)
    {t a : I.Word} {x s : ℝ} {cs : List I.Word} {bs : List ℝ}
    (ht : I.decode? t = some x) (ha : I.decode? a = some s)
    (hc : ListRep I.decode? cs bs) (hx : PortableHorner.Argument x)
    (hs : PortableHorner.Coefficient s) (hb : ∀ b ∈ bs, PortableHorner.Coefficient b)
    (hlen : bs.length ≤ 5)
    (hsize : ((2*bs.length : ℕ) : ℝ)*(I.format.unitRoundoff+(I.format.minSubnormal/2)/margin) < 1) :
    ∃ r, I.decode? (execution (nearestEvenExecution I) t a cs) = some r ∧
      |r-Polynomial.eval x (polynomial s bs)| ≤
        gamma (I.format.unitRoundoff+(I.format.minSubnormal/2)/margin) (2*bs.length)*majorant x s bs := by
  have he : 0 ≤ I.format.minSubnormal/2 := by unfold Format.minSubnormal; positivity
  exact PortableHorner.relative_from_mixed I.format.unitRoundoff_pos.le he hm hmcap
    hcap hecap (nearestEven_realizes I) (nearestEven_mixed_contracts I.format)
    (mixedBox _ hmax)
    (fun x y hz => by simp only [nearestEvenModel,hz,Format.roundFinite_zero])
    (fun x y hz => by simp only [nearestEvenModel,hz,Format.roundFinite_zero])
    ht ha hc hx hs hb hlen hsize

export FPFormatBounds (Bounds bounds32 bounds64)

abbrev mixed32 := @mixed FPBackend.binary32 _ bounds32.unit bounds32.floor bounds32.maximum
abbrev mixed64 := @mixed FPBackend.binary64 _ bounds64.unit bounds64.floor bounds64.maximum
abbrev relative32 := @relative FPBackend.binary32 _ bounds32.unit bounds32.minimum bounds32.maximum
abbrev relative64 := @relative FPBackend.binary64 _ bounds64.unit bounds64.minimum bounds64.maximum


theorem hybrid (I : Interchange) [I.Valid] (bounds : Bounds I.format)
    {initial : I.Word} {s : ℝ} (hi : I.decode? initial = some s) (hs : PortableHorner.Coefficient s)
    {words : List (Heterogeneous.StoredSite I.Word)} {sites : List Heterogeneous.Site}
    (inputs : List.Forall₂ (fun a b => a.1 = b.1 ∧
      I.decode? a.2.1 = some b.2.1 ∧ I.decode? a.2.2 = some b.2.2) words sites)
    (hd : ∀ site ∈ sites, site.2.1 = 0 ∧ PortableHorner.Coefficient site.2.2)
    (hlen : sites.length ≤ 5) :
    I.decode? (words.foldl (Heterogeneous.execute
      (fun _ => (nearestEvenExecution I).add) (fun _ => (nearestEvenExecution I).mul)) initial) =
        some (sites.foldl (Heterogeneous.step (fun _ => nearestEvenModel I.format)) s) ∧
    FoldGuards (Heterogeneous.step (fun _ => nearestEvenModel I.format))
      (Heterogeneous.Audit (fun _ => nearestEvenModel I.format)
        (fun _ _ _ => I.format.unitRoundoff)
        (fun i _ _ => PortableHorner.Hybrid.floor (I.format.minSubnormal/2) i)
        (fun i _ _ => PortableHorner.Hybrid.mulBudget I.format.unitRoundoff i)
        (fun i _ _ => PortableHorner.Hybrid.floor (I.format.minSubnormal/2) i)) s sites :=
  PortableHorner.Hybrid.execution I.format.unitRoundoff_pos.le bounds.unit
    (by unfold Format.minSubnormal;positivity) bounds.floor
    (nearestEven_relative_realizes I) (nearestEven_realizes I)
    (nearestEven_relative_contracts I.format) (nearestEven_mixed_contracts I.format)
    (relativeBox _ bounds.minimum bounds.maximum) (mixedBox _ bounds.maximum)
    (fun x => by simp only [nearestEvenModel,mul_zero,Format.roundFinite_zero])
    hi hs inputs hd hlen

abbrev hybrid32 := @hybrid FPBackend.binary32 _ bounds32
abbrev hybrid64 := @hybrid FPBackend.binary64 _ bounds64


abbrev quarter32 := @margin_relative FPBackend.binary32 _ (1/4 : ℝ) (by norm_num) (by norm_num) bounds32.unit bounds32.floor bounds32.maximum
abbrev eighth32 := @margin_relative FPBackend.binary32 _ (1/8 : ℝ) (by norm_num) (by norm_num) bounds32.unit bounds32.floor bounds32.maximum
abbrev quarter64 := @margin_relative FPBackend.binary64 _ (1/4 : ℝ) (by norm_num) (by norm_num) bounds64.unit bounds64.floor bounds64.maximum
abbrev eighth64 := @margin_relative FPBackend.binary64 _ (1/8 : ℝ) (by norm_num) (by norm_num) bounds64.unit bounds64.floor bounds64.maximum

end PortableHornerFP

/-- info: 'PortableHornerFP.mixed32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFP.mixed32

/-- info: 'PortableHornerFP.mixed64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFP.mixed64

/-- info: 'PortableHornerFP.relative32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFP.relative32

/-- info: 'PortableHornerFP.relative64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFP.relative64

/-- info: 'PortableHornerFP.hybrid32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFP.hybrid32

/-- info: 'PortableHornerFP.hybrid64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFP.hybrid64

/-- info: 'PortableHornerFP.quarter32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFP.quarter32

/-- info: 'PortableHornerFP.eighth32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFP.eighth32

/-- info: 'PortableHornerFP.quarter64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFP.quarter64

/-- info: 'PortableHornerFP.eighth64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFP.eighth64
