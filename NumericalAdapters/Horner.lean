import NumericalAdapters.Fold
import NumericalAdapters.ScalarProfiles
import NumericalAdapters.Profiles

/-! Horner evaluation with descending coefficients after an exact leading coefficient.
Each step rounds the multiplication first and the addition second. The majorant
uses absolute coefficients; the residual records both local underflow allowances. -/
noncomputable section
namespace NumericalAdapters.HornerAnalysis
open NumericalAdapters NumericalAdapters.Profiles

def exactValue (x a : ℝ) (cs : List ℝ) : ℝ :=
  cs.foldl (fun s c => s * x + c) a

def majorant (x a : ℝ) (cs : List ℝ) : ℝ :=
  cs.foldl (fun s c => s * |x| + |c|) |a|

def rounded (m : ScalarModel) (x a : ℝ) (cs : List ℝ) : ℝ :=
  cs.foldl (fun s c => m.mulAdd s x c) a

def sites (m : ScalarModel) (g : ScalarGuards) (x a : ℝ) (cs : List ℝ) : Prop :=
  FoldGuards (fun s c => m.mulAdd s x c)
    (fun s c => g.mul s x ∧ g.add (m.mul s x) c) a cs

def residual (u etaAdd etaMul x : ℝ) (n : ℕ) : ℝ :=
  ((1 + u) * etaMul + etaAdd) * NumericalAdapters.Error.geomWeight ((1 + u)^2 * |x| - 1) n

private theorem guards_append {σ β : Type*} (step : σ → β → σ) (guard : σ → β → Prop)
    (s : σ) (cs ds : List β) :
    FoldGuards step guard s (cs ++ ds) ↔
      FoldGuards step guard s cs ∧ FoldGuards step guard (cs.foldl step s) ds :=
  foldGuards_append step guard s cs ds

theorem majorant_bound (x a : ℝ) (cs : List ℝ) :
    |exactValue x a cs| ≤ majorant x a cs := by
  induction cs using List.reverseRecOn with
  | nil => simp [exactValue, majorant]
  | append_singleton cs c ih =>
      simp only [exactValue, majorant, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
      calc
        _ ≤ |cs.foldl (fun s c => s * x + c) a| * |x| + |c| := by
          simpa [abs_mul] using abs_add_le (cs.foldl (fun s c => s * x + c) a * x) c
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right ih (abs_nonneg x)) le_rfl

theorem majorant_nonneg (x a : ℝ) (cs : List ℝ) : 0 ≤ majorant x a cs :=
  (abs_nonneg _).trans (majorant_bound x a cs)

theorem residual_succ (u etaAdd etaMul x : ℝ) (n : ℕ) :
    residual u etaAdd etaMul x (n + 1) =
      (1 + u)^2 * |x| * residual u etaAdd etaMul x n +
        ((1 + u) * etaMul + etaAdd) := by
  simp only [residual, NumericalAdapters.Error.geomWeight_succ]
  ring

private theorem mixed_step {m : ScalarModel} {g : ScalarGuards}
    {u etaAdd etaMul x r v c E M : ℝ} (hu : 0 ≤ u)
    (h : MixedContracts m g u etaAdd u etaMul)
    (he : |r - v| ≤ E) (hv : |v| ≤ M)
    (hm : g.mul r x) (ha : g.add (m.mul r x) c) :
    |m.mulAdd r x c - (v * x + c)| ≤
      (1 + u)^2 * |x| * E + ((1 + u)^2 - 1) * M * |x| +
        u * |c| + ((1 + u) * etaMul + etaAdd) := by
  have hprod := NumericalAdapters.Error.MixedError.mul hu he (show |x - x| ≤ (0 : ℝ) by simp) (h.mul r x hm)
  have hprod' : |m.mul r x - v * x| ≤ (1 + u) * |x| * E + u * (M * |x|) + etaMul := by
    have hvx : |v * x| ≤ M * |x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hv (abs_nonneg x)
    calc
      _ ≤ (1 + u) * (|x| * E) + u * |v * x| + etaMul := by
        simpa only [mul_zero, zero_add, add_zero] using hprod
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hvx hu]
  have hsum : |v * x + c| ≤ M * |x| + |c| := by
    calc
      _ ≤ |v| * |x| + |c| := by simpa [abs_mul] using abs_add_le (v * x) c
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hv (abs_nonneg x)) le_rfl
  have hadd := NumericalAdapters.Error.MixedError.add hu hprod' (show |c - c| ≤ (0 : ℝ) by simp)
    (h.add (m.mul r x) c ha)
  calc
    _ ≤ (1 + u) * ((1 + u) * |x| * E + u * (M * |x|) + etaMul) +
        u * |v * x + c| + etaAdd := by simpa only [add_zero, ScalarModel.mulAdd] using hadd
    _ ≤ (1 + u) * ((1 + u) * |x| * E + u * (M * |x|) + etaMul) +
        u * (M * |x| + |c|) + etaAdd := by gcongr
    _ = _ := by ring


@[simp] theorem exactValue_append (x a : ℝ) (cs : List ℝ) (c : ℝ) :
    exactValue x a (cs ++ [c]) = exactValue x a cs * x + c := by
  simp [exactValue, List.foldl_append]
@[simp] theorem majorant_append (x a : ℝ) (cs : List ℝ) (c : ℝ) :
    majorant x a (cs ++ [c]) = majorant x a cs * |x| + |c| := by
  simp [majorant, List.foldl_append]
@[simp] theorem rounded_append (m : ScalarModel) (x a : ℝ) (cs : List ℝ) (c : ℝ) :
    rounded m x a (cs ++ [c]) = m.mulAdd (rounded m x a cs) x c := by
  simp [rounded, List.foldl_append]

theorem mixed_bound {m : ScalarModel} {g : ScalarGuards} {u etaAdd etaMul : ℝ}
    (hu : 0 ≤ u) (h : MixedContracts m g u etaAdd u etaMul)
    (x a : ℝ) (cs : List ℝ) (hsites : sites m g x a cs) :
    |rounded m x a cs - exactValue x a cs| ≤
      NumericalAdapters.Error.growth u (2 * cs.length) * majorant x a cs +
        residual u etaAdd etaMul x cs.length := by
  revert hsites
  induction cs using List.reverseRecOn with
  | nil =>
      intro _
      simp [rounded, exactValue, NumericalAdapters.Error.growth, residual]
  | append_singleton cs c ih =>
      intro hs
      have hg := (guards_append (fun s c => m.mulAdd s x c)
        (fun s c => g.mul s x ∧ g.add (m.mul s x) c) a cs [c]).mp hs
      have hi := ih hg.1
      have hstep := mixed_step hu h hi (majorant_bound x a cs) hg.2.1.1 hg.2.1.2
      have hc : u ≤ NumericalAdapters.Error.growth u (2 * (cs.length + 1)) := by
        simpa [NumericalAdapters.Error.growth] using NumericalAdapters.Error.growth_mono hu (m := 1)
          (n := 2 * (cs.length + 1)) (by omega)
      have hco : (1 + u)^2 * NumericalAdapters.Error.growth u (2 * cs.length) + ((1 + u)^2 - 1) =
          NumericalAdapters.Error.growth u (2 * (cs.length + 1)) := by
        unfold NumericalAdapters.Error.growth
        rw [show 2 * (cs.length + 1) = 2 * cs.length + 2 by omega, pow_add]
        ring
      simp only [rounded_append, exactValue_append, majorant_append, List.length_append,
        List.length_singleton]
      calc
        _ ≤ (1 + u)^2 * |x| *
            (NumericalAdapters.Error.growth u (2 * cs.length) * majorant x a cs +
              residual u etaAdd etaMul x cs.length) +
            ((1 + u)^2 - 1) * majorant x a cs * |x| +
            u * |c| + ((1 + u) * etaMul + etaAdd) := hstep
        _ = ((1 + u)^2 * NumericalAdapters.Error.growth u (2 * cs.length) + ((1 + u)^2 - 1)) *
            (majorant x a cs * |x|) + u * |c| +
            (1 + u)^2 * |x| * residual u etaAdd etaMul x cs.length +
            ((1 + u) * etaMul + etaAdd) := by ring
        _ ≤ NumericalAdapters.Error.growth u (2 * (cs.length + 1)) * (majorant x a cs * |x| + |c|) +
            (1 + u)^2 * |x| * residual u etaAdd etaMul x cs.length +
            ((1 + u) * etaMul + etaAdd) := by
          rw [hco]
          nlinarith [mul_le_mul_of_nonneg_right hc (abs_nonneg c)]
        _ = _ := by rw [residual_succ]; ring


theorem mixed_gamma_bound {m : ScalarModel} {g : ScalarGuards} {u etaAdd etaMul : ℝ}
    (hu : 0 ≤ u) (h : MixedContracts m g u etaAdd u etaMul)
    (x a : ℝ) (cs : List ℝ) (hsites : sites m g x a cs)
    (hsize : ((2 * cs.length : ℕ) : ℝ) * u < 1) :
    |rounded m x a cs - exactValue x a cs| ≤
      NumericalAdapters.Error.gamma u (2 * cs.length) * majorant x a cs +
        residual u etaAdd etaMul x cs.length :=
  (mixed_bound hu h x a cs hsites).trans (add_le_add
    (mul_le_mul_of_nonneg_right (NumericalAdapters.Error.growth_le_gamma hu _ hsize)
      (majorant_nonneg x a cs)) le_rfl)

theorem relative_bound {m : ScalarModel} {g : ScalarGuards} {u : ℝ}
    (hu : 0 ≤ u) (h : RelativeContracts m g u u)
    (x a : ℝ) (cs : List ℝ) (hsites : sites m g x a cs) :
    |rounded m x a cs - exactValue x a cs| ≤
      NumericalAdapters.Error.growth u (2 * cs.length) * majorant x a cs := by
  have hm : MixedContracts m g u 0 u 0 :=
    ⟨fun x y hg => relative_mixed (h.add x y hg) le_rfl,
      fun x y hg => relative_mixed (h.mul x y hg) le_rfl⟩
  simpa [residual] using mixed_bound hu hm x a cs hsites

theorem relative_gamma_bound {m : ScalarModel} {g : ScalarGuards} {u : ℝ}
    (hu : 0 ≤ u) (h : RelativeContracts m g u u)
    (x a : ℝ) (cs : List ℝ) (hsites : sites m g x a cs)
    (hsize : ((2 * cs.length : ℕ) : ℝ) * u < 1) :
    |rounded m x a cs - exactValue x a cs| ≤
      NumericalAdapters.Error.gamma u (2 * cs.length) * majorant x a cs :=
  (relative_bound hu h x a cs hsites).trans
    (mul_le_mul_of_nonneg_right (NumericalAdapters.Error.growth_le_gamma hu _ hsize) (majorant_nonneg x a cs))


/-- The stored leading coefficient is a; cs lists the remaining coefficients in
descending degree order. Leading zeros can lower natDegree without removing sites. -/
def polynomial (a : ℝ) (cs : List ℝ) : Polynomial ℝ :=
  cs.foldl (fun p c => p * Polynomial.X + Polynomial.C c) (Polynomial.C a)

@[simp] theorem polynomial_append (a : ℝ) (cs : List ℝ) (c : ℝ) :
    polynomial a (cs ++ [c]) = polynomial a cs * Polynomial.X + Polynomial.C c := by
  simp [polynomial, List.foldl_append]

theorem polynomial_eval (x a : ℝ) (cs : List ℝ) :
    Polynomial.eval x (polynomial a cs) = exactValue x a cs := by
  induction cs using List.reverseRecOn with
  | nil => simp [polynomial, exactValue]
  | append_singleton cs c ih =>
      simp [Polynomial.eval_add, Polynomial.eval_mul, ih]

theorem polynomial_degree_le (a : ℝ) (cs : List ℝ) :
    (polynomial a cs).natDegree ≤ cs.length := by
  induction cs using List.reverseRecOn with
  | nil => simp [polynomial]
  | append_singleton cs c ih =>
      rw [polynomial_append]
      simp only [List.length_append, List.length_singleton]
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · calc
          _ ≤ (polynomial a cs).natDegree + Polynomial.X.natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ cs.length + 1 := by simpa using Nat.add_le_add_right ih 1
      · simp

/-- A polynomial-facing bound retains the actual 2*length rounding count, even
when leading zero coefficients lower the mathematical degree. -/
theorem mixed_polynomial_gamma {m : ScalarModel} {g : ScalarGuards}
    {u etaAdd etaMul : ℝ} (hu : 0 ≤ u) (h : MixedContracts m g u etaAdd u etaMul)
    (x a : ℝ) (cs : List ℝ) (hsites : sites m g x a cs)
    (hsize : ((2 * cs.length : ℕ) : ℝ) * u < 1) :
    |rounded m x a cs - Polynomial.eval x (polynomial a cs)| ≤
      NumericalAdapters.Error.gamma u (2 * cs.length) * majorant x a cs +
        residual u etaAdd etaMul x cs.length := by
  rw [polynomial_eval]
  exact mixed_gamma_bound hu h x a cs hsites hsize

end NumericalAdapters.HornerAnalysis
