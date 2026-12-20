import NumericalAdapters.BinaryParameters

namespace FP.Adapters.ParameterTests
open NumericalAdapters

/-- The same downstream range consequence works for either standard format. -/
theorem finite_endpoint_below_midpoint (p : BinaryParameters) :
    p.maxFinite < p.overflowThreshold := p.maxFinite_lt_overflowThreshold

example : BinaryParameters.binary32.highamEmin = -125 ∧
    BinaryParameters.binary32.emin = -126 := by decide
example : BinaryParameters.binary64.highamEmax = 1024 ∧
    BinaryParameters.binary64.emax = 1023 := by decide

/-- A source-facing maxFinite guard also supplies the stronger midpoint upper guard. -/
theorem max_guard_implies_midpoint {p : BinaryParameters} {x : ℝ}
    (h : |x| ≤ p.maxFinite) : |x| < p.overflowThreshold :=
  h.trans_lt p.maxFinite_lt_overflowThreshold

end FP.Adapters.ParameterTests
