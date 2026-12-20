import NumericalAdapters.Profiles

/-! Correlated witnesses retain the SAME delta/rho pair, its disjoint branches,
and separate strict/closed bound predicates. Generic mixed decomposition does
not establish this stronger contract. -/
noncomputable section
namespace NumericalAdapters
open Error Profiles

structure CorrelatedWitness (relative additive : ℝ → Prop)
    (exact computed delta rho : ℝ) : Prop where
  equation : computed = exact * (1 + delta) + rho
  relative_bound : relative delta
  additive_bound : additive rho
  disjoint : delta = 0 ∨ rho = 0

namespace CorrelatedWitness
variable {R A R' A' : ℝ → Prop} {x y d r u eta v theta : ℝ}

theorem of_product_zero (he : y = x * (1 + d) + r) (hd : R d) (hr : A r)
    (hp : d * r = 0) : CorrelatedWitness R A x y d r :=
  ⟨he, hd, hr, mul_eq_zero.mp hp⟩

theorem product_zero (h : CorrelatedWitness R A x y d r) : d * r = 0 := by
  rcases h.disjoint with hd | hr <;> simp [*]

theorem weaken (h : CorrelatedWitness R A x y d r)
    (hr : ∀ z, R z → R' z) (ha : ∀ z, A z → A' z) :
    CorrelatedWitness R' A' x y d r :=
  ⟨h.equation, hr d h.relative_bound, ha r h.additive_bound, h.disjoint⟩

theorem strict_relative_of_slack
    (h : CorrelatedWitness (fun z => |z| ≤ u) (fun z => |z| ≤ eta) x y d r)
    (hu : u < v) (he : eta ≤ theta) :
    CorrelatedWitness (fun z => |z| < v) (fun z => |z| ≤ theta) x y d r :=
  h.weaken (fun _ hz => hz.trans_lt hu) (fun _ hz => hz.trans he)

theorem strict_both_of_slack
    (h : CorrelatedWitness (fun z => |z| ≤ u) (fun z => |z| ≤ eta) x y d r)
    (hu : u < v) (he : eta < theta) :
    CorrelatedWitness (fun z => |z| < v) (fun z => |z| < theta) x y d r :=
  h.weaken (fun _ hz => hz.trans_lt hu) (fun _ hz => hz.trans_lt he)

theorem mixed
    (h : CorrelatedWitness (fun z => |z| ≤ u) (fun z => |z| ≤ eta) x y d r) :
    Error.MixedError u eta x y := by
  unfold Error.MixedError
  rw [h.equation, show x * (1 + d) + r - x = x * d + r by ring]
  calc
    |x * d + r| ≤ |x| * |d| + |r| := by simpa [abs_mul] using abs_add_le (x * d) r
    _ ≤ |x| * u + eta := add_le_add
      (mul_le_mul_of_nonneg_left h.relative_bound (abs_nonneg x)) h.additive_bound
    _ = u * |x| + eta := by ring

theorem relative_of_zero_additive
    (h : CorrelatedWitness (fun z => |z| ≤ u) A x y d r) (hr : r = 0) :
    Error.RelativeError u x y :=
  ⟨d, h.relative_bound, by simpa [hr] using h.equation⟩


end CorrelatedWitness

abbrev CorrelatedProfile {ι : Type*} (spec model : ι → ℝ) (guard : ι → Prop)
    (relative additive : ι → ℝ → Prop) :=
  OperationErrorOn spec model guard
    (fun i x y => ∃ d r, CorrelatedWitness (relative i) (additive i) x y d r)

theorem CorrelatedProfile.execution {ι α : Type*} {spec model : ι → ℝ}
    {guard : ι → Prop} {relative additive : ι → ℝ → Prop}
    {execute : ι → α} {decode : α → Option ℝ}
    (hr : OperationRealizesOn execute decode model guard)
    (he : CorrelatedProfile spec model guard relative additive) {i : ι} (hg : guard i) :
    ∃ y d r, decode (execute i) = some y ∧
      CorrelatedWitness (relative i) (additive i) (spec i) y d r := by
  obtain ⟨d, r, h⟩ := he.bound i hg
  exact ⟨model i, d, r, hr.value i hg, h⟩

end NumericalAdapters
