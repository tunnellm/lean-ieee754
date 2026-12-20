import FloatLibFormatBounds
import HornerProof
import FloatLibNumericalAdapter

noncomputable section
namespace PortableHornerFloatLib
open NumericalAdapters NumericalAdapters.Error NumericalAdapters.HornerAnalysis
open FloatLib.Floats.Formats.BinaryInterchange FloatLibBackend

theorem mixedBox (fmt : FloatFormat) (hmax : 20 ≤ Model.toReal (Model.posMaxFinite fmt)) :
    PortableHorner.GuardBox (rangeGuards fmt) := by
  constructor
  · intro s x hslo hshi hx
    change |s| * |x| ≤ Model.toReal (Model.posMaxFinite fmt)
    have sx0 : 0 ≤ s := by linarith
    have x0 : 0 ≤ x := by rcases hx with rfl | hx; norm_num; linarith [hx.1]
    have x1 : x ≤ 1 := by rcases hx with rfl | hx; norm_num; exact hx.2
    rw [abs_of_nonneg sx0,abs_of_nonneg x0]
    nlinarith
  · intro p c hp hphi hc
    change |p| + |c| ≤ Model.toReal (Model.posMaxFinite fmt)
    have hpa : |p| ≤ 18 := abs_le.mpr ⟨by linarith,hphi⟩
    have hca : |c| ≤ 2 := by rw [abs_of_nonneg (by linarith [hc.1])];exact hc.2
    linarith

theorem relativeBox (fmt : FloatFormat) (hmin : Model.minNormalAt fmt ≤ 1/4)
    (hmax : 20 ≤ Model.toReal (Model.posMaxFinite fmt)) :
    PortableHorner.GuardBox (relativeGuards fmt) := by
  constructor
  · intro s x hslo hshi hx
    refine ⟨(mixedBox fmt hmax).mul s x hslo hshi hx, ?_⟩
    rcases hx with rfl | ⟨hxlo,hxhi⟩
    · exact Or.inl (by ring)
    · right
      rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
      nlinarith
  · intro p c hp hphi hc
    refine ⟨(mixedBox fmt hmax).add p c hp hphi hc, Or.inr ?_⟩
    rw [abs_of_nonneg (by linarith [hc.1] : 0 ≤ p+c)]
    linarith [hc.1]

theorem mixed (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (hcap : Model.unitRoundoffAt fmt ≤ 1/1000)
    (hecap : Model.underflowErrorAt fmt ≤ 1/1000)
    (hmax : 20 ≤ Model.toReal (Model.posMaxFinite fmt))
    {t a : Model fmt} {x s : ℝ} {cs : List (Model fmt)} {bs : List ℝ}
    (ht : finiteDecode fmt t = some x) (ha : finiteDecode fmt a = some s)
    (hc : ListRep (finiteDecode fmt) cs bs) (hx : PortableHorner.Argument x)
    (hs : PortableHorner.Coefficient s) (hb : ∀ b ∈ bs, PortableHorner.Coefficient b)
    (hlen : bs.length ≤ 5)
    (hsize : ((2*bs.length : ℕ) : ℝ)*Model.unitRoundoffAt fmt < 1) :
    ∃ r, finiteDecode fmt (HornerAnalysis.execution (FloatLibBackend.execution fmt) t a cs) = some r ∧
      |r-Polynomial.eval x (polynomial s bs)| ≤
        gamma (Model.unitRoundoffAt fmt) (2*bs.length)*majorant x s bs +
          residual (Model.unitRoundoffAt fmt) (Model.underflowErrorAt fmt) (Model.underflowErrorAt fmt) x bs.length :=
  PortableHorner.mixed_execution (unit_nonneg fmt) hcap hecap
    (FloatLibBackend.realizes fmt hfmt) (mixed_contracts fmt) (mixedBox _ hmax)
    ht ha hc hx hs hb hlen hsize

theorem relative (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (hcap : Model.unitRoundoffAt fmt ≤ 1/1000) (hmin : Model.minNormalAt fmt ≤ 1/4)
    (hmax : 20 ≤ Model.toReal (Model.posMaxFinite fmt))
    {t a : Model fmt} {x s : ℝ} {cs : List (Model fmt)} {bs : List ℝ}
    (ht : finiteDecode fmt t = some x) (ha : finiteDecode fmt a = some s)
    (hc : ListRep (finiteDecode fmt) cs bs) (hx : PortableHorner.Argument x)
    (hs : PortableHorner.Coefficient s) (hb : ∀ b ∈ bs, PortableHorner.Coefficient b)
    (hlen : bs.length ≤ 5)
    (hsize : ((2*bs.length : ℕ) : ℝ)*Model.unitRoundoffAt fmt < 1) :
    ∃ r, finiteDecode fmt (HornerAnalysis.execution (FloatLibBackend.execution fmt) t a cs) = some r ∧
      |r-Polynomial.eval x (polynomial s bs)| ≤
        gamma (Model.unitRoundoffAt fmt) (2*bs.length)*majorant x s bs :=
  PortableHorner.relative_execution (unit_nonneg fmt) hcap
    (relative_realizes fmt hfmt) (relative_contracts fmt) (relativeBox _ hmin hmax)
    ht ha hc hx hs hb hlen hsize

theorem margin_relative (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) {margin : ℝ}
    (hm : 0 < margin) (hmcap : margin ≤ 1/4)
    (hcap : Model.unitRoundoffAt fmt ≤ 1/1000)
    (hecap : Model.underflowErrorAt fmt ≤ 1/1000)
    (hmax : 20 ≤ Model.toReal (Model.posMaxFinite fmt))
    {t a : Model fmt} {x s : ℝ} {cs : List (Model fmt)} {bs : List ℝ}
    (ht : finiteDecode fmt t = some x) (ha : finiteDecode fmt a = some s)
    (hc : ListRep (finiteDecode fmt) cs bs) (hx : PortableHorner.Argument x)
    (hs : PortableHorner.Coefficient s) (hb : ∀ b ∈ bs, PortableHorner.Coefficient b)
    (hlen : bs.length ≤ 5)
    (hsize : ((2*bs.length : ℕ) : ℝ)*(Model.unitRoundoffAt fmt+Model.underflowErrorAt fmt/margin) < 1) :
    ∃ r, finiteDecode fmt (HornerAnalysis.execution (FloatLibBackend.execution fmt) t a cs) = some r ∧
      |r-Polynomial.eval x (polynomial s bs)| ≤
        gamma (Model.unitRoundoffAt fmt+Model.underflowErrorAt fmt/margin) (2*bs.length)*majorant x s bs :=
  PortableHorner.relative_from_mixed (unit_nonneg fmt) (underflow_nonneg fmt) hm hmcap
    hcap hecap (FloatLibBackend.realizes fmt hfmt) (mixed_contracts fmt) (mixedBox _ hmax)
    (fun x y hz => by simp only [FloatLibBackend.model,hz,Model.roundAt_zero])
    (fun x y hz => by simp only [FloatLibBackend.model,hz,Model.roundAt_zero])
    ht ha hc hx hs hb hlen hsize

export FloatLibFormatBounds (Bounds bounds32 bounds64)

abbrev mixed32 := @mixed FloatFormat.binary32 FloatFormat.isIEEE_binary32 bounds32.unit bounds32.floor bounds32.maximum
abbrev mixed64 := @mixed FloatFormat.binary64 FloatFormat.isIEEE_binary64 bounds64.unit bounds64.floor bounds64.maximum
abbrev relative32 := @relative FloatFormat.binary32 FloatFormat.isIEEE_binary32 bounds32.unit bounds32.minimum bounds32.maximum
abbrev relative64 := @relative FloatFormat.binary64 FloatFormat.isIEEE_binary64 bounds64.unit bounds64.minimum bounds64.maximum


theorem hybrid (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (bounds : Bounds fmt)
    {initial : Model fmt} {s : ℝ} (hi : (finiteDecode fmt) initial = some s) (hs : PortableHorner.Coefficient s)
    {words : List (Heterogeneous.StoredSite (Model fmt))} {sites : List Heterogeneous.Site}
    (inputs : List.Forall₂ (fun a b => a.1 = b.1 ∧
      (finiteDecode fmt) a.2.1 = some b.2.1 ∧ (finiteDecode fmt) a.2.2 = some b.2.2) words sites)
    (hd : ∀ site ∈ sites, site.2.1 = 0 ∧ PortableHorner.Coefficient site.2.2)
    (hlen : sites.length ≤ 5) :
    (finiteDecode fmt) (words.foldl (Heterogeneous.execute
      (fun _ => (FloatLibBackend.execution fmt).add) (fun _ => (FloatLibBackend.execution fmt).mul)) initial) =
        some (sites.foldl (Heterogeneous.step (fun _ => FloatLibBackend.model fmt)) s) ∧
    FoldGuards (Heterogeneous.step (fun _ => FloatLibBackend.model fmt))
      (Heterogeneous.Audit (fun _ => FloatLibBackend.model fmt)
        (fun _ _ _ => Model.unitRoundoffAt fmt)
        (fun i _ _ => PortableHorner.Hybrid.floor (Model.underflowErrorAt fmt) i)
        (fun i _ _ => PortableHorner.Hybrid.mulBudget (Model.unitRoundoffAt fmt) i)
        (fun i _ _ => PortableHorner.Hybrid.floor (Model.underflowErrorAt fmt) i)) s sites :=
  PortableHorner.Hybrid.execution (unit_nonneg fmt) bounds.unit
    (underflow_nonneg fmt) bounds.floor
    (relative_realizes fmt hfmt) (FloatLibBackend.realizes fmt hfmt)
    (relative_contracts fmt) (mixed_contracts fmt)
    (relativeBox _ bounds.minimum bounds.maximum) (mixedBox _ bounds.maximum)
    (fun x => by simp only [FloatLibBackend.model,mul_zero,Model.roundAt_zero])
    hi hs inputs hd hlen

abbrev hybrid32 := @hybrid FloatFormat.binary32 FloatFormat.isIEEE_binary32 bounds32
abbrev hybrid64 := @hybrid FloatFormat.binary64 FloatFormat.isIEEE_binary64 bounds64


abbrev quarter32 := @margin_relative FloatFormat.binary32 FloatFormat.isIEEE_binary32 (1/4 : ℝ) (by norm_num) (by norm_num) bounds32.unit bounds32.floor bounds32.maximum
abbrev eighth32 := @margin_relative FloatFormat.binary32 FloatFormat.isIEEE_binary32 (1/8 : ℝ) (by norm_num) (by norm_num) bounds32.unit bounds32.floor bounds32.maximum
abbrev quarter64 := @margin_relative FloatFormat.binary64 FloatFormat.isIEEE_binary64 (1/4 : ℝ) (by norm_num) (by norm_num) bounds64.unit bounds64.floor bounds64.maximum
abbrev eighth64 := @margin_relative FloatFormat.binary64 FloatFormat.isIEEE_binary64 (1/8 : ℝ) (by norm_num) (by norm_num) bounds64.unit bounds64.floor bounds64.maximum

end PortableHornerFloatLib

/-- info: 'PortableHornerFloatLib.mixed32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFloatLib.mixed32

/-- info: 'PortableHornerFloatLib.mixed64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFloatLib.mixed64

/-- info: 'PortableHornerFloatLib.relative32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFloatLib.relative32

/-- info: 'PortableHornerFloatLib.relative64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFloatLib.relative64

/-- info: 'PortableHornerFloatLib.hybrid32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFloatLib.hybrid32

/-- info: 'PortableHornerFloatLib.hybrid64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFloatLib.hybrid64

/-- info: 'PortableHornerFloatLib.quarter32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFloatLib.quarter32

/-- info: 'PortableHornerFloatLib.eighth32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFloatLib.eighth32

/-- info: 'PortableHornerFloatLib.quarter64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFloatLib.quarter64

/-- info: 'PortableHornerFloatLib.eighth64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHornerFloatLib.eighth64
