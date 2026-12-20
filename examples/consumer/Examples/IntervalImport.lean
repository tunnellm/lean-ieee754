import FP.Range.Interval

-- Keep this import isolated so the FP umbrella cannot mask a missing re-export.
example {u ε x y : ℝ} (hu : 0 ≤ u) (hε : 0 ≤ ε) (h : FP.MixedError u ε x y) :
    ∃ δ ρ : ℝ, |δ| ≤ u ∧ |ρ| ≤ ε ∧ y = x * (1 + δ) + ρ :=
  (FP.mixedError_decomposition hu hε).mp h
