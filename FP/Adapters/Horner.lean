import NumericalAdapters.Horner
import NumericalAdapters.Fold
import FP.Adapters.Scalar
import FP.Adapters.Profiles

/-! Horner evaluation with descending coefficients after an exact leading coefficient.
Each step rounds the multiplication first and the addition second. The majorant
uses absolute coefficients; the residual records both local underflow allowances. -/
noncomputable section
namespace FP.Adapters.Horner
open NumericalAdapters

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
  ((1 + u) * etaMul + etaAdd) * FP.geomWeight ((1 + u)^2 * |x| - 1) n



theorem majorant_bound (x a : ℝ) (cs : List ℝ) :
    |exactValue x a cs| ≤ majorant x a cs :=
  NumericalAdapters.HornerAnalysis.majorant_bound x a cs


theorem majorant_nonneg (x a : ℝ) (cs : List ℝ) : 0 ≤ majorant x a cs :=
  NumericalAdapters.HornerAnalysis.majorant_nonneg x a cs


theorem residual_succ (u etaAdd etaMul x : ℝ) (n : ℕ) :
    residual u etaAdd etaMul x (n + 1) =
      (1 + u)^2 * |x| * residual u etaAdd etaMul x n +
        ((1 + u) * etaMul + etaAdd) :=
  NumericalAdapters.HornerAnalysis.residual_succ u etaAdd etaMul x n




@[simp] theorem exactValue_append (x a : ℝ) (cs : List ℝ) (c : ℝ) :
    exactValue x a (cs ++ [c]) = exactValue x a cs * x + c :=
  NumericalAdapters.HornerAnalysis.exactValue_append x a cs c


@[simp] theorem majorant_append (x a : ℝ) (cs : List ℝ) (c : ℝ) :
    majorant x a (cs ++ [c]) = majorant x a cs * |x| + |c| :=
  NumericalAdapters.HornerAnalysis.majorant_append x a cs c


@[simp] theorem rounded_append (m : ScalarModel) (x a : ℝ) (cs : List ℝ) (c : ℝ) :
    rounded m x a (cs ++ [c]) = m.mulAdd (rounded m x a cs) x c :=
  NumericalAdapters.HornerAnalysis.rounded_append m x a cs c


theorem mixed_bound {m : ScalarModel} {g : ScalarGuards} {u etaAdd etaMul : ℝ}
    (hu : 0 ≤ u) (h : MixedContracts m g u etaAdd u etaMul)
    (x a : ℝ) (cs : List ℝ) (hsites : sites m g x a cs) :
    |rounded m x a cs - exactValue x a cs| ≤
      FP.growth u (2 * cs.length) * majorant x a cs +
        residual u etaAdd etaMul x cs.length :=
  NumericalAdapters.HornerAnalysis.mixed_bound hu h x a cs hsites


theorem mixed_gamma_bound {m : ScalarModel} {g : ScalarGuards} {u etaAdd etaMul : ℝ}
    (hu : 0 ≤ u) (h : MixedContracts m g u etaAdd u etaMul)
    (x a : ℝ) (cs : List ℝ) (hsites : sites m g x a cs)
    (hsize : ((2 * cs.length : ℕ) : ℝ) * u < 1) :
    |rounded m x a cs - exactValue x a cs| ≤
      FP.gamma u (2 * cs.length) * majorant x a cs +
        residual u etaAdd etaMul x cs.length :=
  NumericalAdapters.HornerAnalysis.mixed_gamma_bound hu h x a cs hsites hsize


theorem relative_bound {m : ScalarModel} {g : ScalarGuards} {u : ℝ}
    (hu : 0 ≤ u) (h : RelativeContracts m g u u)
    (x a : ℝ) (cs : List ℝ) (hsites : sites m g x a cs) :
    |rounded m x a cs - exactValue x a cs| ≤
      FP.growth u (2 * cs.length) * majorant x a cs :=
  NumericalAdapters.HornerAnalysis.relative_bound hu h x a cs hsites


theorem relative_gamma_bound {m : ScalarModel} {g : ScalarGuards} {u : ℝ}
    (hu : 0 ≤ u) (h : RelativeContracts m g u u)
    (x a : ℝ) (cs : List ℝ) (hsites : sites m g x a cs)
    (hsize : ((2 * cs.length : ℕ) : ℝ) * u < 1) :
    |rounded m x a cs - exactValue x a cs| ≤
      FP.gamma u (2 * cs.length) * majorant x a cs :=
  NumericalAdapters.HornerAnalysis.relative_gamma_bound hu h x a cs hsites hsize

/-- The stored leading coefficient is a; cs lists the remaining coefficients in
descending degree order. Leading zeros can lower natDegree without removing sites. -/
def polynomial (a : ℝ) (cs : List ℝ) : Polynomial ℝ :=
  cs.foldl (fun p c => p * Polynomial.X + Polynomial.C c) (Polynomial.C a)

@[simp] theorem polynomial_append (a : ℝ) (cs : List ℝ) (c : ℝ) :
    polynomial a (cs ++ [c]) = polynomial a cs * Polynomial.X + Polynomial.C c :=
  NumericalAdapters.HornerAnalysis.polynomial_append a cs c


theorem polynomial_eval (x a : ℝ) (cs : List ℝ) :
    Polynomial.eval x (polynomial a cs) = exactValue x a cs :=
  NumericalAdapters.HornerAnalysis.polynomial_eval x a cs


theorem polynomial_degree_le (a : ℝ) (cs : List ℝ) :
    (polynomial a cs).natDegree ≤ cs.length :=
  NumericalAdapters.HornerAnalysis.polynomial_degree_le a cs

/-- A polynomial-facing bound retains the actual 2*length rounding count, even
when leading zero coefficients lower the mathematical degree. -/
theorem mixed_polynomial_gamma {m : ScalarModel} {g : ScalarGuards}
    {u etaAdd etaMul : ℝ} (hu : 0 ≤ u) (h : MixedContracts m g u etaAdd u etaMul)
    (x a : ℝ) (cs : List ℝ) (hsites : sites m g x a cs)
    (hsize : ((2 * cs.length : ℕ) : ℝ) * u < 1) :
    |rounded m x a cs - Polynomial.eval x (polynomial a cs)| ≤
      FP.gamma u (2 * cs.length) * majorant x a cs +
        residual u etaAdd etaMul x cs.length :=
  NumericalAdapters.HornerAnalysis.mixed_polynomial_gamma hu h x a cs hsites hsize



end FP.Adapters.Horner
