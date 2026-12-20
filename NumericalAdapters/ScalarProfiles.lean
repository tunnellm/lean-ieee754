import NumericalAdapters.Scalar
import NumericalAdapters.Error.Mixed

/-! Conventional relative and mixed scalar-operation contracts. -/
namespace NumericalAdapters
abbrev RelativeContracts (model : ScalarModel) (guards : ScalarGuards) (uAdd uMul : ℝ) :=
  ErrorOn model guards (Error.RelativeError uAdd) (Error.RelativeError uMul)

abbrev MixedContracts (model : ScalarModel) (guards : ScalarGuards)
    (uAdd etaAdd uMul etaMul : ℝ) :=
  ErrorOn model guards (Error.MixedError uAdd etaAdd) (Error.MixedError uMul etaMul)

variable {α : Type*} {exec : ScalarExecution α} {model : ScalarModel}
  {guards : ScalarGuards} {uAdd etaAdd uMul etaMul : ℝ}

theorem MixedContracts.mulAdd_bound
    (herr : MixedContracts model guards uAdd etaAdd uMul etaMul)
    (hreal : RealizesOn exec model guards) (huAdd : 0 ≤ uAdd)
    {a b c : α} {x y z : ℝ}
    (ha : exec.decode a = some x) (hb : exec.decode b = some y)
    (hc : exec.decode c = some z) (hm : guards.mul x y)
    (hs : guards.add (model.mul x y) z) :
    ∃ r, exec.decode (exec.mulAdd a b c) = some r ∧
      |r - (x * y + z)| ≤ (1 + uAdd) * (uMul * |x * y| + etaMul) +
        uAdd * |x * y + z| + etaAdd := by
  obtain ⟨p, r, _, hr, hpm, hra⟩ := hreal.transfer_mulAdd herr ha hb hc hm hs
  refine ⟨r, hr, ?_⟩
  have h := Error.MixedError.add huAdd hpm (show |z - z| ≤ (0 : ℝ) by simp) hra
  simpa only [add_zero] using h
end NumericalAdapters
