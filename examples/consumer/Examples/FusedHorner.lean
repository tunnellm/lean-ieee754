import FP

/-! Binary32 Horner with one nearest-even FMA per trailing coefficient.
The guard applies to the exact fused expression at each computed prefix. -/
noncomputable section
namespace Examples.FusedHorner
open FP.IEEE NumericalAdapters FPBackend.Bindings HornerAnalysis

def step := fma fp32

theorem accuracy {t a : fp32.Word} {cs : List fp32.Word} {x s : ℝ} {bs : List ℝ}
    (ht : fp32.decode? t = some x) (ha : fp32.decode? a = some s)
    (hc : ListRep fp32.decode? cs bs)
    (hg : FusedHorner.sites step.model step.guard x s bs)
    (hsize : (bs.length : ℝ) * fp32.format.unitRoundoff < 1) :
    ∃ r, fp32.decode? (FusedHorner.execution step t a cs) = some r ∧
      |r - Polynomial.eval x (polynomial s bs)| ≤
        Error.gamma fp32.format.unitRoundoff bs.length * majorant x s bs +
          FusedHorner.residual fp32.format.unitRoundoff (fp32.format.minSubnormal / 2)
            x bs.length :=
  FusedHorner.mixed_execution_gamma step fp32.format.unitRoundoff_pos.le
    (fma_mixed fp32) ht ha hc hg hsize

open FP.Range

/-- One certificate covers an entire family of quadratics. -/
theorem quadratic {t a b c : fp32.Word} {x s y z : ℝ}
    (ht : fp32.decode? t = some x) (ha : fp32.decode? a = some s)
    (hb : fp32.decode? b = some y) (hc : fp32.decode? c = some z)
    (hx : |x| ≤ 1) (hs : |s| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    ∃ r, fp32.decode? (FusedHorner.execution step t a [b, c]) = some r ∧
      |r - Polynomial.eval x (polynomial s [y, z])| ≤
        Error.gamma fp32.format.unitRoundoff 2 * majorant x s [y, z] +
          FusedHorner.residual fp32.format.unitRoundoff (fp32.format.minSubnormal / 2) x 2 := by
  let U := Interval.symmetric 1
  have mem : ∀ w : ℝ, |w| ≤ 1 → U.Contains w :=
    fun _ h => Interval.contains_symmetric (by simpa using h)
  obtain ⟨J, check⟩ := Option.isSome_iff_exists.mp
    (show (FusedRange.checkFold (.ofFormat fp32.format) U U [U,U]).isSome = true from
      by decide +kernel)
  obtain ⟨r, hr, _, herr⟩ := FP.Adapters.FusedHorner.checked_execution_gamma fp32 (bs := [y,z]) ht ha (.cons hb (.cons hc .nil))
    (mem x hx) (mem s hs) (.cons (mem y hy) (.cons (mem z hz) .nil)) check
    (by change (2 : ℝ) * binary32.unitRoundoff < 1; norm_num)
  exact ⟨r, hr, herr⟩

end Examples.FusedHorner

/-- info: 'Examples.FusedHorner.accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Examples.FusedHorner.accuracy

/-- info: 'FP.Adapters.FusedHorner.checked_execution_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.FusedHorner.checked_execution_gamma

/-- info: 'Examples.FusedHorner.quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Examples.FusedHorner.quadratic
