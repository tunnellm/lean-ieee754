import FP.Range.HornerDomain

namespace FP.Range.HornerDomain.Tests
open FP.Adapters FP.Adapters.HornerDomain NumericalAdapters FP.IEEE

/-- Zero arguments satisfy the same per-site lower/upper guards without division
or a nonzero-argument hypothesis. The coefficient list remains arbitrary. -/
theorem zero_argument32 (cs : List ℝ)
    (hcs : ∀ c ∈ cs, Coefficient c) (hlen : cs.length ≤ 5) :
    Horner.sites (nearestEvenModel binary32) (safeGuards binary32) 0 1 cs :=
  (binary32_domain (Or.inl rfl) (by constructor <;> norm_num) cs hcs hlen).1

/-- The full five-step domain has a strictly positive final running value. -/
theorem five_step64 {x a : ℝ} (hx : Argument x) (ha : Coefficient a)
    (cs : List ℝ) (hcs : ∀ c ∈ cs, Coefficient c) (hlen : cs.length = 5) :
    1 / 2 ≤ Horner.rounded (nearestEvenModel binary64) x a cs ∧
      Horner.rounded (nearestEvenModel binary64) x a cs ≤ 17 := by
  have h := (binary64_domain hx ha cs hcs (by omega)).2
  norm_num [Invariant, hlen] at h
  exact h

example : ¬ Coefficient (-1) := by norm_num [Coefficient]
example : ¬ ([1, 1, 1, 1, 1, 1] : List ℝ).length ≤ 5 := by decide +kernel

end FP.Range.HornerDomain.Tests
