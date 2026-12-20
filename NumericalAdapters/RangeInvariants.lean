import NumericalAdapters.LowerRangeCore
import NumericalAdapters.Schedule
import NumericalAdapters.ProfileStrengthening

/-! Evidence for a specified affine recurrence. Each step rounds the exact
affine expression once; these rules do not substitute for separate mul/add sites. -/
noncomputable section
namespace NumericalAdapters.RangeInvariants
open Error Profiles Normality LowerRange Schedule

theorem rounding_input_of_bounds {minimum threshold x : ℝ}
    (hz : x = 0 ∨ minimum ≤ |x|) (hu : |x| < threshold) :
    RoundingInput minimum threshold x :=
  hz.elim Or.inl (fun hl => Or.inr ⟨hl, hu⟩)

/-- A representable exact branch needs no lower input margin. Its stored-value
classification and flags still require separate evidence. -/
theorem profile_of_input_or_exact {ι : Type*} {spec model : ι → ℝ}
    {certified : ι → Prop} {budget : ι → ℝ} (minimum threshold : ℝ)
    (hb : ∀ i, certified i → 0 ≤ budget i)
    (hn : RelativeProfile spec model
      (fun i => certified i ∧ RoundingInput minimum threshold (spec i)) budget)
    (hc : ∀ i, certified i →
      RoundingInput minimum threshold (spec i) ∨ ExactError (spec i) (model i)) :
    RelativeProfile spec model certified budget :=
  relative_profile_of_exact_or_guarded hn hb
    (fun i hi => (hc i hi).elim (fun h => Or.inr ⟨hi,h⟩) Or.inl)

/-- Preservation proves both rounding-input guards and storage evidence at
visited states; initialization does not imply preservation. -/
theorem recurrence_evidence {α : Type*} {decode : α → Option ℝ}
    {run : ℕ → α → α} {step spec : ℕ → ℝ → ℝ} {P : ℕ → ℝ → Prop}
    (minimum threshold : ℝ) (n : ℕ)
    {initial : α} {s : ℝ} (hd : decode initial = some s) (hi : P 0 s)
    (preserve : ∀ k s, k < n → P k s →
      RoundingInput minimum threshold (spec k s) ∧
      (step k s = 0 ∨ minimum ≤ |step k s|) ∧ P (k + 1) (step k s))
    (hr : ∀ k a s, decode a = some s → RoundingInput minimum threshold (spec k s) →
      decode (run k a) = some (step k s)) :
    decode (recurrence run initial n) = some (recurrence step s n) ∧
    P n (recurrence step s n) ∧
    (∀ k, k < n →
      RoundingInput minimum threshold (spec k (recurrence step s k)) ∧
      NormalStorage minimum decode (run k (recurrence run initial k))) := by
  have hp : ∀ k, k ≤ n → P k (recurrence step s k) := by
    intro k
    induction k with
    | zero => intro _; exact hi
    | succ k ih =>
      intro hk
      exact (preserve k _ (by omega) (ih (by omega))).2.2
  have hg : ∀ k, k < n → RoundingInput minimum threshold (spec k (recurrence step s k)) :=
    fun k hk => (preserve k _ hk (hp k hk.le)).1
  have transfer : ∀ k, k ≤ n →
      decode (recurrence run initial k) = some (recurrence step s k) := by
    intro k hk
    exact recurrence_transfer hr hd k (fun j hj => hg j (lt_of_lt_of_le hj hk))
  refine ⟨transfer n le_rfl, hp n le_rfl, ?_⟩
  intro k hk
  obtain ⟨hguard, hstorage, _⟩ := preserve k _ hk (hp k hk.le)
  exact ⟨hguard, _, hr _ _ _ (transfer k hk.le) hguard, hstorage⟩

/-- A quantitative box for a single-rounding affine update s/2 + 2m. -/
theorem affine_preserve {m threshold u eta s : ℝ} {round : ℝ → ℝ}
    (hm : 0 < m) (ht : 5 * m < threshold) (hu : 0 ≤ u) (hu1 : u ≤ 1/10)
    (he : 0 ≤ eta) (he1 : eta ≤ m/10)
    (hs : m ≤ s ∧ s ≤ 6*m)
    (hr : MixedError u eta (s/2+2*m) (round (s/2+2*m))) :
    RoundingInput m threshold (s/2+2*m) ∧
      m ≤ round (s/2+2*m) ∧ round (s/2+2*m) ≤ 6*m := by
  have hz : 0 < s/2+2*m := by linarith [hs.1]
  have hupper : s/2+2*m ≤ 5*m := by linarith [hs.2]
  have budget : u * |s/2+2*m| + eta ≤ 3*m/5 := by
    rw [abs_of_pos hz]
    have hprod := mul_le_mul_of_nonneg_right hu1 hz.le
    have hcap : (1/10 : ℝ) * (s/2+2*m) ≤ m/2 := by linarith
    linarith
  have herr := abs_le.mp (hr.trans budget)
  refine ⟨Or.inr ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [abs_of_pos hz]; linarith [hs.1]
  · rw [abs_of_pos hz]; exact hupper.trans_lt ht
  · linarith [hs.1, herr.1]
  · linarith [herr.2]

end NumericalAdapters.RangeInvariants
