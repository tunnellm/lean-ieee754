import NumericalAdapters.Horner
import NumericalAdapters.Providers

/-! Fused Horner evaluation uses one ternary operation on the accumulator,
argument and next coefficient, in that order. The provider determines the
format and rounding mode. Its mixed profile bounds this single rounding of
the exact `s * x + c` at each visited site. -/
noncomputable section
namespace NumericalAdapters.FusedHorner
open NumericalAdapters.Error NumericalAdapters.Profiles NumericalAdapters.Providers
open NumericalAdapters.HornerAnalysis (exactValue exactValue_append majorant majorant_append
  majorant_bound majorant_nonneg polynomial polynomial_eval)

/-- The leading coefficient is the initial accumulator. The remaining
coefficients are supplied in descending degree order. -/
def rounded (model : ℝ × ℝ × ℝ → ℝ) (x a : ℝ) (cs : List ℝ) : ℝ :=
  cs.foldl (fun s c => model (s, x, c)) a

/-- Each guard sees the accumulator computed by the preceding fused steps. -/
def sites (model : ℝ × ℝ × ℝ → ℝ) (guard : ℝ × ℝ × ℝ → Prop)
    (x a : ℝ) (cs : List ℝ) : Prop :=
  FoldGuards (fun s c => model (s, x, c)) (fun s c => guard (s, x, c)) a cs

def execution {F : Type*} {decode : F → Option ℝ} (fma : Ternary decode)
    (t a : F) (cs : List F) : F :=
  cs.foldl (fun s c => fma.run (s, t, c)) a

theorem execution_refines {F : Type*} {decode : F → Option ℝ} (fma : Ternary decode)
    {t a : F} {x s : ℝ} {cs : List F} {bs : List ℝ}
    (ht : decode t = some x) (ha : decode a = some s) (hc : ListRep decode cs bs)
    (hg : sites fma.model fma.guard x s bs) :
    decode (execution fma t a cs) = some (rounded fma.model x s bs) := by
  apply foldl_transfer (rep := ScalarRep decode) (inputRep := ScalarRep decode) _ hc ha hg
  intro acc value coeff b hacc hcoeff hsite
  exact fma.realizes (acc, t, coeff) (value, x, b) ⟨hacc, ht, hcoeff⟩ hsite

/-- The local additive allowance is amplified by `(1 + u) * |x|` per later step. -/
def residual (u eta x : ℝ) (n : ℕ) : ℝ :=
  eta * geomWeight ((1 + u) * |x| - 1) n

theorem residual_succ (u eta x : ℝ) (n : ℕ) :
    residual u eta x (n + 1) = (1 + u) * |x| * residual u eta x n + eta := by
  simp only [residual, geomWeight_succ]
  ring

@[simp] theorem rounded_append (model : ℝ × ℝ × ℝ → ℝ) (x a : ℝ) (cs : List ℝ) (c : ℝ) :
    rounded model x a (cs ++ [c]) = model (rounded model x a cs, x, c) := by
  simp [rounded, List.foldl_append]

private theorem mixed_step {model : ℝ × ℝ × ℝ → ℝ} {guard : ℝ × ℝ × ℝ → Prop}
    {u eta r v x c E M : ℝ} (hu : 0 ≤ u)
    (h : MixedProfile Spec.fma model guard (fun _ => u) (fun _ => eta))
    (he : |r - v| ≤ E) (hv : |v| ≤ M) (hg : guard (r, x, c)) :
    |model (r, x, c) - (v * x + c)| ≤ (1 + u) * |x| * E + u * (M * |x| + |c|) + eta := by
  have hprod : |r * x - v * x| ≤ E * |x| := by
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right he (abs_nonneg x)
  have hsum : |v * x + c| ≤ M * |x| + |c| := calc
    _ ≤ |v| * |x| + |c| := by simpa only [abs_mul] using abs_add_le (v * x) c
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hv (abs_nonneg x)) le_rfl
  have hlocal : MixedError u eta (r * x + c) (model (r, x, c)) := h.bound _ hg
  calc
    _ ≤ (1 + u) * (E * |x|) + u * |v * x + c| + eta := by
      simpa only [add_zero] using MixedError.add hu hprod (show |c - c| ≤ (0 : ℝ) by simp) hlocal
    _ ≤ (1 + u) * (E * |x|) + u * (M * |x| + |c|) + eta := by gcongr
    _ = _ := by ring

/-- Mixed forward error with one rounding site per coefficient after the leader. -/
theorem mixed_bound {model : ℝ × ℝ × ℝ → ℝ} {guard : ℝ × ℝ × ℝ → Prop} {u eta : ℝ}
    (hu : 0 ≤ u) (h : MixedProfile Spec.fma model guard (fun _ => u) (fun _ => eta))
    (x a : ℝ) (cs : List ℝ) (hs : sites model guard x a cs) :
    |rounded model x a cs - exactValue x a cs| ≤
      growth u cs.length * majorant x a cs + residual u eta x cs.length := by
  revert hs
  induction cs using List.reverseRecOn with
  | nil =>
      intro _
      simp [rounded, exactValue, growth, residual]
  | append_singleton cs c ih =>
      intro hs
      have hg := (foldGuards_append (fun s c => model (s, x, c))
        (fun s c => guard (s, x, c)) a cs [c]).mp hs
      have hstep := mixed_step hu h (ih hg.1) (majorant_bound x a cs) hg.2.1
      have hc : u ≤ growth u (cs.length + 1) := by
        simpa [growth] using growth_mono hu (m := 1) (n := cs.length + 1) (by omega)
      have hgrowth : growth u (cs.length + 1) = (1 + u) * growth u cs.length + u := by
        unfold growth
        rw [pow_succ]
        ring
      rw [rounded_append, exactValue_append, majorant_append, List.length_append,
        List.length_singleton, residual_succ]
      calc
        _ ≤ (1 + u) * |x| * (growth u cs.length * majorant x a cs + residual u eta x cs.length) +
            u * (majorant x a cs * |x| + |c|) + eta := hstep
        _ = growth u (cs.length + 1) * (majorant x a cs * |x|) + u * |c| +
            ((1 + u) * |x| * residual u eta x cs.length + eta) := by rw [hgrowth]; ring
        _ ≤ _ := by rw [mul_add]; gcongr

/-- The decoded fused result satisfies a polynomial forward error bound.
The gamma count is the number of supplied trailing coefficients, including
any sites retained when leading zeros lower the polynomial degree. -/
theorem mixed_execution_gamma {F : Type*} {decode : F → Option ℝ} (fma : Ternary decode)
    {u eta : ℝ} (hu : 0 ≤ u)
    (he : MixedProfile Spec.fma fma.model fma.guard (fun _ => u) (fun _ => eta))
    {t a : F} {x s : ℝ} {cs : List F} {bs : List ℝ}
    (ht : decode t = some x) (ha : decode a = some s) (hc : ListRep decode cs bs)
    (hg : sites fma.model fma.guard x s bs) (hsize : (bs.length : ℝ) * u < 1) :
    ∃ r, decode (execution fma t a cs) = some r ∧
      |r - Polynomial.eval x (polynomial s bs)| ≤
        gamma u bs.length * majorant x s bs + residual u eta x bs.length := by
  refine ⟨rounded fma.model x s bs, execution_refines fma ht ha hc hg, ?_⟩
  rw [polynomial_eval]
  exact (mixed_bound hu he x s bs hg).trans (add_le_add
    (mul_le_mul_of_nonneg_right (growth_le_gamma hu _ hsize) (majorant_nonneg x s bs)) le_rfl)

end NumericalAdapters.FusedHorner
