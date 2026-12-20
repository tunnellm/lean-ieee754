import NumericalAdapters.BinaryParameters
import NumericalAdapters.Error.Basic
import NumericalAdapters.Operation
import Mathlib.Analysis.SpecificLimits.Basic

/-! Explicit quadratic envelopes. Coefficients are supplied data, not hidden
existentials selected after an error value. Floors stay in the leading budget
unless a separate linear/quadratic domination theorem is provided.
A precision-parameter family is not an arithmetic realization family. -/
noncomputable section
namespace NumericalAdapters.FirstOrder
open Filter
open scoped Topology

structure Bound (u leading coefficient value : ℝ) : Prop where
  coefficient_nonneg : 0 ≤ coefficient
  bound : value ≤ leading + coefficient * u ^ 2

theorem Bound.mono {u leading C value smaller : ℝ} (h : Bound u leading C value)
    (hs : smaller ≤ value) : Bound u leading C smaller :=
  ⟨h.coefficient_nonneg, hs.trans h.bound⟩

theorem Bound.weaken {u leading C value D : ℝ} (h : Bound u leading C value)
    (hc : C ≤ D) : Bound u leading D value :=
  ⟨h.coefficient_nonneg.trans hc,
    h.bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (sq_nonneg u)))⟩

theorem Bound.add {u l1 l2 C1 C2 v1 v2 : ℝ}
    (h1 : Bound u l1 C1 v1) (h2 : Bound u l2 C2 v2) :
    Bound u (l1+l2) (C1+C2) (v1+v2) := by
  refine ⟨add_nonneg h1.coefficient_nonneg h2.coefficient_nonneg, ?_⟩
  linarith [h1.bound, h2.bound]

theorem Bound.scale {u leading C value scale : ℝ}
    (h : Bound u leading C value) (hs : 0 ≤ scale) :
    Bound u (leading * scale) (C * scale) (value * scale) := by
  refine ⟨mul_nonneg h.coefficient_nonneg hs, ?_⟩
  have hb := mul_le_mul_of_nonneg_right h.bound hs
  nlinarith only [hb]

/-- A floor of order u changes the leading coefficient. -/
theorem linear_floor {u c C floor value a : ℝ}
    (h : Bound u (c*u+floor) C value) (hf : floor ≤ a*u) :
    Bound u ((c+a)*u) C value := by
  exact ⟨h.coefficient_nonneg, by nlinarith only [h.bound, hf]⟩

/-- Moving a floor into the remainder requires an explicit quadratic majorant. -/
theorem quadratic_floor {u leading C floor value D : ℝ}
    (h : Bound u (leading+floor) C value) (hD : 0 ≤ D)
    (hf : floor ≤ D*u^2) :
    Bound u leading (C+D) value := by
  exact ⟨add_nonneg h.coefficient_nonneg hD, by nlinarith only [h.bound, hf]⟩

theorem gamma_expansion {u : ℝ} (n : ℕ) (hn : (n:ℝ)*u < 1) :
    Error.gamma u n = (n:ℝ)*u + ((n:ℝ)^2/(1-(n:ℝ)*u))*u^2 := by
  have hd : 1-(n:ℝ)*u ≠ 0 := ne_of_gt (sub_pos.mpr hn)
  unfold Error.gamma
  field_simp [hd]
  ring

theorem gamma_exact_coefficient {u : ℝ} (n : ℕ) (hn : (n:ℝ)*u < 1) :
    Bound u ((n:ℝ)*u) ((n:ℝ)^2/(1-(n:ℝ)*u)) (Error.gamma u n) :=
  ⟨div_nonneg (sq_nonneg _) (sub_pos.mpr hn).le,
    (gamma_expansion n hn).le⟩

/-- The coefficient n²/(1-cap) is independent of the computed value and u
whenever the same count and cap are used. -/
theorem gamma_capped_coefficient {u cap : ℝ} (n : ℕ)
    (hsize : (n:ℝ)*u ≤ cap) (hc : cap < 1) :
    Bound u ((n:ℝ)*u) ((n:ℝ)^2/(1-cap)) (Error.gamma u n) :=
  (gamma_exact_coefficient n (hsize.trans_lt hc)).weaken
    (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith))

theorem gamma_budget {u cap mass floor value : ℝ} (n : ℕ)
    (hm : 0 ≤ mass) (hsize : (n:ℝ)*u ≤ cap) (hc : cap < 1)
    (hv : value ≤ Error.gamma u n * mass + floor) :
    Bound u ((n:ℝ)*u*mass+floor) (((n:ℝ)^2/(1-cap))*mass) value := by
  have h := (gamma_capped_coefficient n hsize hc).scale hm
  exact ⟨h.coefficient_nonneg, by linarith [h.bound]⟩

/-- A product of leading-order envelopes uses a common u cap. -/
theorem product_remainder {u cap c1 c2 C1 C2 v1 v2 : ℝ}
    (hu : 0 ≤ u) (huCap : u ≤ cap) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hv2 : 0 ≤ v2) (h1 : Bound u (c1*u) C1 v1) (h2 : Bound u (c2*u) C2 v2) :
    Bound u 0 ((c1+C1*cap)*(c2+C2*cap)) (v1*v2) := by
  have hp : 0 ≤ cap := hu.trans huCap
  have hc : 0 ≤ (c1+C1*cap)*(c2+C2*cap) :=
    mul_nonneg (add_nonneg hc1 (mul_nonneg h1.coefficient_nonneg hp))
      (add_nonneg hc2 (mul_nonneg h2.coefficient_nonneg hp))
  have a1 : v1 ≤ u*(c1+C1*cap) := by
    have := mul_le_mul_of_nonneg_left huCap h1.coefficient_nonneg
    nlinarith [h1.bound]
  have a2 : v2 ≤ u*(c2+C2*cap) := by
    have := mul_le_mul_of_nonneg_left huCap h2.coefficient_nonneg
    nlinarith [h2.bound]
  refine ⟨hc, ?_⟩
  have hb := mul_le_mul a1 a2 hv2
    (mul_nonneg hu (add_nonneg hc1 (mul_nonneg h1.coefficient_nonneg hp)))
  nlinarith only [hb]

theorem execution {ι α : Type*} {execute : ι → α} {decode : α → Option ℝ}
    {spec model : ι → ℝ} {guard : ι → Prop} {u leading C : ι → ℝ}
    (hr : OperationRealizesOn execute decode model guard)
    (he : OperationErrorOn spec model guard
      (fun i x y => Bound (u i) (leading i) (C i) |y-x|))
    {i : ι} (hg : guard i) :
    ∃ result, decode (execute i) = some result ∧
      Bound (u i) (leading i) (C i) |result-spec i| :=
  hr.transfer he i hg

/-- Parameters for increasing precision. Exponent bounds remain supplied;
these numbers alone do not certify any execution or uniform range invariant. -/
def precisionParameters (base : BinaryParameters) (n : ℕ) : BinaryParameters :=
  ⟨base.precision+n, base.emin, base.emax,
    by have := base.precision_pos; omega, base.exponent_order⟩

theorem precision_unit (base : BinaryParameters) (n : ℕ) :
    (precisionParameters base n).unitRoundoff = base.unitRoundoff*(1/2:ℝ)^n := by
  change (2:ℝ)^(-((base.precision+n:ℕ):ℤ)) =
    (2:ℝ)^(-(base.precision:ℤ)) * (1/2:ℝ)^n
  simp only [Nat.cast_add, neg_add, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    zpow_neg, zpow_natCast, one_div, inv_pow]

theorem precision_unit_le_base (base : BinaryParameters) (n : ℕ) :
    (precisionParameters base n).unitRoundoff ≤ base.unitRoundoff := by
  rw [precision_unit]
  have hp : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  simpa using mul_le_mul_of_nonneg_left hp base.unitRoundoff_pos.le

theorem precision_count_cap (base : BinaryParameters) (n count : ℕ) (cap : ℝ)
    (h : (count:ℝ)*base.unitRoundoff ≤ cap) :
    (count:ℝ)*(precisionParameters base n).unitRoundoff ≤ cap :=
  (mul_le_mul_of_nonneg_left (precision_unit_le_base base n) (Nat.cast_nonneg count)).trans h

theorem precision_unit_tendsto (base : BinaryParameters) :
    Tendsto (fun n => (precisionParameters base n).unitRoundoff) atTop (𝓝 0) := by
  simp only [precision_unit]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).const_mul base.unitRoundoff

/-- A fixed positive lower bound, including choosing between binary32 and
binary64, is incompatible with convergence to zero on a nontrivial filter. -/
theorem not_tendsto_zero_of_lower {ι : Type*} {l : Filter ι} [NeBot l]
    {u : ι → ℝ} {a : ℝ} (ha : 0 < a) (hl : ∀ i, a ≤ u i) :
    ¬Tendsto u l (𝓝 0) := by
  intro h
  have hs : ∀ᶠ i in l, u i < a := (tendsto_order.mp h).2 a ha
  obtain ⟨i, hi⟩ := hs.exists
  exact (not_lt_of_ge (hl i)) hi

end NumericalAdapters.FirstOrder
