import NumericalAdapterCore

/-! A descending triangular solve with a fixed zero-seeded masked dot, one
subtraction and one division per row. Lower/current vector entries are masked
to zero; all n product/add sites are retained, including masked products. -/
namespace PortableTriangular
open NumericalAdapters
open scoped BigOperators

def entry {F : Type*} {n : ℕ} (zero : F) (x : Fin n → F) (k : ℕ) : F :=
  if h : k < n then x ⟨k,h⟩ else zero

def mask {F : Type*} {n : ℕ} (zero : F) (x : Fin n → F) (i : Fin n) (k : ℕ) : F :=
  if h : k < n then if i.val < k then x ⟨k,h⟩ else zero else zero

def dot {F : Type*} (zero : F) (add mul : F → F → F) (x y : ℕ → F) : ℕ → F
  | 0 => zero
  | k+1 => add (dot zero add mul x y k) (mul (x k) (y k))

def row {F : Type*} {n : ℕ} (zero : F) (add mul sub div : F → F → F)
    (A : Fin n → Fin n → F) (b : Fin n → F) (x : Fin n → F) (i : Fin n) : F :=
  div (sub (b i) (dot zero add mul (entry zero (A i)) (mask zero x i) n)) (A i i)

def step {F : Type*} {n : ℕ} (zero : F) (add mul sub div : F → F → F)
    (A : Fin n → Fin n → F) (b : Fin n → F) (k : ℕ) (x : Fin n → F) : Fin n → F :=
  if h : k < n then
    let i : Fin n := ⟨n-1-k,by omega⟩
    Function.update x i (row zero add mul sub div A b x i)
  else x

def trace {F : Type*} {n : ℕ} (zero : F) (add mul sub div : F → F → F)
    (A : Fin n → Fin n → F) (b : Fin n → F) (k : ℕ) : Fin n → F :=
  Schedule.recurrence (step zero add mul sub div A b) (fun _ => zero) k

def solve {F : Type*} {n : ℕ} (zero : F) (add mul sub div : F → F → F)
    (A : Fin n → Fin n → F) (b : Fin n → F) : Fin n → F :=
  trace zero add mul sub div A b n

theorem mask_tail {F : Type*} {n : ℕ} (zero : F) {x y : Fin n → F} (i : Fin n)
    (h : ∀ j, i.val < j.val → x j = y j) : mask zero x i = mask zero y i := by
  funext k
  by_cases hk : k < n
  · by_cases hi : i.val < k
    · simp only [mask,dif_pos hk,if_pos hi,h ⟨k,hk⟩ hi]
    · simp only [mask,dif_pos hk,if_neg hi]
  · simp only [mask,dif_neg hk]

theorem row_tail {F : Type*} {n : ℕ} (zero : F) (add mul sub div : F → F → F)
    (A : Fin n → Fin n → F) (b : Fin n → F) {x y : Fin n → F} (i : Fin n)
    (h : ∀ j, i.val < j.val → x j = y j) :
    row zero add mul sub div A b x i = row zero add mul sub div A b y i := by
  simp only [row,mask_tail zero i h]

theorem stable_after {F : Type*} {n : ℕ} (zero : F) (add mul sub div : F → F → F)
    (A : Fin n → Fin n → F) (b : Fin n → F) (k : ℕ) (i : Fin n)
    (done : n-k ≤ i.val) : ∀ l, k ≤ l → l ≤ n →
      trace zero add mul sub div A b l i = trace zero add mul sub div A b k i := by
  intro l hkl
  induction l, hkl using Nat.le_induction with
  | base => intro _; rfl
  | succ l hkl ih =>
    intro hln
    have hl : l < n := by omega
    have ne : i ≠ (⟨n-1-l,by omega⟩ : Fin n) := by
      intro he
      have hv := congrArg Fin.val he
      dsimp at hv
      omega
    change step zero add mul sub div A b l (trace zero add mul sub div A b l) i = _
    simp only [step,dif_pos hl,Function.update_of_ne ne]
    exact ih (by omega)

theorem solve_row {F : Type*} {n : ℕ} (zero : F) (add mul sub div : F → F → F)
    (A : Fin n → Fin n → F) (b : Fin n → F) (i : Fin n) :
    solve zero add mul sub div A b i =
      row zero add mul sub div A b (solve zero add mul sub div A b) i := by
  let k := n-1-i.val
  have hk : k < n := by dsimp [k]; omega
  have idx : (⟨n-1-k,by omega⟩ : Fin n) = i := by apply Fin.ext; dsimp [k]; omega
  have written : trace zero add mul sub div A b (k+1) i =
      row zero add mul sub div A b (trace zero add mul sub div A b k) i := by
    change step zero add mul sub div A b k (trace zero add mul sub div A b k) i = _
    simp [step,hk,idx]
  have kept := stable_after zero add mul sub div A b (k+1) i
    (by dsimp [k]; omega) n (by omega) le_rfl
  have tail : ∀ j : Fin n, i.val < j.val →
      trace zero add mul sub div A b k j = solve zero add mul sub div A b j := by
    intro j hj
    exact (stable_after zero add mul sub div A b k j (by dsimp [k]; omega)
      n (by omega) le_rfl).symm
  exact kept.trans (written.trans (row_tail zero add mul sub div A b i tail))

noncomputable section
open Error Profiles

def model (round : ℝ → ℝ) : ScalarModel :=
  ⟨fun x y => round (x+y),fun x y => round (x*y)⟩

def rowModel {n : ℕ} (round : ℝ → ℝ) (A : Fin n → Fin n → ℝ) (b x : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  row 0 (model round).add (model round).mul (fun x y => round (x-y))
    (fun x y => round (x/y)) A b x i

def solveModel {n : ℕ} (round : ℝ → ℝ) (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ) : Fin n → ℝ :=
  solve 0 (model round).add (model round).mul (fun x y => round (x-y))
    (fun x y => round (x/y)) A b

def traceModel {n : ℕ} (round : ℝ → ℝ) (A : Fin n → Fin n → ℝ)
    (b : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  trace 0 (model round).add (model round).mul (fun x y => round (x-y))
    (fun x y => round (x/y)) A b k

theorem dot_model (round : ℝ → ℝ) (x y : ℕ → ℝ) (n : ℕ) :
    dot 0 (model round).add (model round).mul x y n = DotAnalysis.roundedDot round x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change round (dot 0 (model round).add (model round).mul x y n+round (x n*y n)) =
      round (DotAnalysis.roundedDot round x y n+round (x n*y n))
    rw [ih]

def RowGuards {n : ℕ} (round : ℝ → ℝ) (P : ℝ → Prop)
    (A : Fin n → Fin n → ℝ) (b x : Fin n → ℝ) (i : Fin n) : Prop :=
  let d := DotAnalysis.roundedDot round (entry 0 (A i)) (mask 0 x i) n
  DotAnalysis.SafeTrace P round (entry 0 (A i)) (mask 0 x i) n ∧ P (b i-d) ∧
    A i i ≠ 0 ∧ P (round (b i-d)/A i i)

def LoopGuards {n : ℕ} (round : ℝ → ℝ) (P : ℝ → Prop)
    (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ) : Prop :=
  ∀ k (hk : k < n), RowGuards round P A b (traceModel round A b k) ⟨n-1-k,by omega⟩

theorem final_guards {n : ℕ} {round : ℝ → ℝ} {P : ℝ → Prop}
    {A : Fin n → Fin n → ℝ} {b : Fin n → ℝ} (hg : LoopGuards round P A b) (i : Fin n) :
    RowGuards round P A b (solveModel round A b) i := by
  let k := n-1-i.val
  have hk : k < n := by dsimp [k]; omega
  have idx : (⟨n-1-k,by omega⟩ : Fin n) = i := by apply Fin.ext; dsimp [k]; omega
  have hgi : RowGuards round P A b (traceModel round A b k) i := by
    simpa only [idx] using hg k hk
  have tail : ∀ j : Fin n, i.val < j.val →
      traceModel round A b k j = solveModel round A b j := by
    intro j hj
    exact (stable_after 0 (model round).add (model round).mul
      (fun x y => round (x-y)) (fun x y => round (x/y)) A b k j
      (by dsimp [k]; omega) n (by omega) le_rfl).symm
  simpa only [RowGuards,mask_tail 0 i tail] using hgi

/-- Only the operations requested by this example are grouped here; error laws
are supplied independently of these guarded finite-execution interpretations. -/
structure Native (F : Type*) (round : ℝ → ℝ) (P : ℝ → Prop) where
  exec : ScalarExecution F
  zero : F
  zero_rep : exec.decode zero = some 0
  sub : F → F → F
  div : F → F → F
  realizes : RealizesOn exec (model round) ⟨fun x y => P (x+y),fun x y => P (x*y)⟩
  sub_realizes : ∀ a b x y, exec.decode a = some x → exec.decode b = some y → P (x-y) →
    exec.decode (sub a b) = some (round (x-y))
  div_realizes : ∀ a b x y, exec.decode a = some x → exec.decode b = some y →
    y ≠ 0 → P (x/y) → exec.decode (div a b) = some (round (x/y))

theorem native_dot {F : Type*} {round : ℝ → ℝ} {P : ℝ → Prop} (native : Native F round P)
    (a b : ℕ → F) (x y : ℕ → ℝ) (ha : ∀ k, native.exec.decode (a k) = some (x k))
    (hb : ∀ k, native.exec.decode (b k) = some (y k)) (n : ℕ)
    (hg : DotAnalysis.SafeTrace P round x y n) :
    native.exec.decode (dot native.zero native.exec.add native.exec.mul a b n) =
      some (DotAnalysis.roundedDot round x y n) := by
  induction n with
  | zero => exact native.zero_rep
  | succ n ih =>
    have prev := ih (fun k hk => hg k (by omega))
    have prod := native.realizes.mul _ _ _ _ (ha n) (hb n) (hg n (by omega)).1
    exact native.realizes.add _ _ _ _ prev prod (hg n (by omega)).2

theorem native_row {F : Type*} {n : ℕ} {round : ℝ → ℝ} {P : ℝ → Prop}
    (native : Native F round P) (a : Fin n → Fin n → F) (rhs : Fin n → F)
    (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (ha : MatrixRep native.exec.decode a A) (hb : FunctionRep native.exec.decode rhs b)
    {words : Fin n → F} {values : Fin n → ℝ} (hs : FunctionRep native.exec.decode words values)
    (i : Fin n) (hg : RowGuards round P A b values i) :
    native.exec.decode (row native.zero native.exec.add native.exec.mul native.sub native.div a rhs words i) =
      some (rowModel round A b values i) := by
  have coefficients : ∀ k, native.exec.decode (entry native.zero (a i) k) = some (entry 0 (A i) k) := by
    intro k
    by_cases hk : k < n
    · simpa only [entry,dif_pos hk] using ha i ⟨k,hk⟩
    · simpa only [entry,dif_neg hk] using native.zero_rep
  have tail : ∀ k, native.exec.decode (mask native.zero words i k) = some (mask 0 values i k) := by
    intro k
    by_cases hk : k < n
    · by_cases hi : i.val < k
      · simpa only [mask,dif_pos hk,if_pos hi] using hs ⟨k,hk⟩
      · simpa only [mask,dif_pos hk,if_neg hi] using native.zero_rep
    · simpa only [mask,dif_neg hk] using native.zero_rep
  have d := native_dot native _ _ _ _ coefficients tail n hg.1
  have s := native.sub_realizes _ _ _ _ (hb i) d hg.2.1
  have q := native.div_realizes _ _ _ _ s (ha i i) hg.2.2.1 hg.2.2.2
  simpa only [rowModel,row,dot_model] using q

theorem native_execution {F : Type*} {n : ℕ} {round : ℝ → ℝ} {P : ℝ → Prop}
    (native : Native F round P) (a : Fin n → Fin n → F) (rhs : Fin n → F)
    (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (ha : MatrixRep native.exec.decode a A) (hb : FunctionRep native.exec.decode rhs b)
    (hg : LoopGuards round P A b) :
    FunctionRep native.exec.decode
      (solve native.zero native.exec.add native.exec.mul native.sub native.div a rhs)
      (solveModel round A b) := by
  have stepRep : ∀ k words values, FunctionRep native.exec.decode words values →
      (if hk : k < n then RowGuards round P A b values ⟨n-1-k,by omega⟩ else True) →
      FunctionRep native.exec.decode
        (step native.zero native.exec.add native.exec.mul native.sub native.div a rhs k words)
        (step 0 (model round).add (model round).mul (fun x y => round (x-y))
          (fun x y => round (x/y)) A b k values) := by
    intro k words values hrep guards
    by_cases hk : k < n
    · have hrow := native_row native a rhs A b ha hb hrep ⟨n-1-k,by omega⟩ (by simpa [hk] using guards)
      simpa only [step,dif_pos hk, rowModel, FunctionRep] using StateUpdates.update hrep ⟨n-1-k,by omega⟩ hrow
    · simpa only [step,dif_neg hk] using hrep
  exact Schedule.recurrence_transfer stepRep (fun _ => native.zero_rep) n
    (fun k hk => by simpa only [dif_pos hk, traceModel, trace] using hg k hk)

/-- Absolute terms from the masked dot, subtraction, and division. -/
def rowFloor (u eta : ℝ) (n : ℕ) (d : ℝ) : ℝ :=
  (1+u)^2 * DotAnalysis.dotResidual u eta n + (1+u+|d|)*eta

theorem rowFloor_nonneg {u eta : ℝ} (hu : 0 ≤ u) (he : 0 ≤ eta) (n : ℕ) (d : ℝ) :
    0 ≤ rowFloor u eta n d := by
  unfold rowFloor
  positivity [DotAnalysis.dotResidual_nonneg hu he n]

/-- Local elimination: the quotient residual is scaled by the actual pivot.
The additive division term therefore contributes `|d| * eta`. -/
theorem elimination_residual {u eta b d q qhat shat x M B : ℝ} {n : ℕ}
    (hu : 0 ≤ u) (he : 0 ≤ eta) (hd : d ≠ 0) (hM : 0 ≤ M)
    (hq : |q| ≤ M) (hdot : |qhat-q| ≤ growth u (2*n)*M+B)
    (hsub : MixedError u eta (b-qhat) shat)
    (hdiv : MixedError u eta (shat/d) x) :
    |d*x+q-b| ≤ growth u (2*n+2) * (|b|+M) +
      (1+u)^2*B+(1+u+|d|)*eta := by
  have hs : |shat| ≤ (1+u)*|b-qhat|+eta := by
    calc
      _ = |(shat-(b-qhat))+(b-qhat)| := by congr 1; ring
      _ ≤ |shat-(b-qhat)|+|b-qhat| := abs_add_le _ _
      _ ≤ _ := by dsimp [MixedError] at hsub; linarith
  have hdv : |d*x-shat| ≤ u*|shat|+|d| *eta := by
    have hmul : d*(x-shat/d) = d*x-shat := by field_simp
    calc
      _ = |d| * |x-shat/d| := by rw [← abs_mul,hmul]
      _ ≤ |d| *(u*|shat/d|+eta) := mul_le_mul_of_nonneg_left hdiv (abs_nonneg d)
      _ = _ := by rw [abs_div]; field_simp
  have hab : |b-qhat| ≤ |b|+|q|+|qhat-q| := by
    calc
      _ = |b-q-(qhat-q)| := by congr 1; ring
      _ ≤ |b-q|+|qhat-q| := abs_sub (b-q) (qhat-q)
      _ ≤ _ := by linarith [abs_sub b q]
  have habound : |b-qhat| ≤ |b|+(1+growth u (2*n))*M+B := by nlinarith
  have htriangle : |d*x+q-b| ≤ |d*x-shat|+|shat-(b-qhat)|+|qhat-q| := by
    calc
      _ = |(d*x-shat)+(shat-(b-qhat))-(qhat-q)| := by congr 1; ring
      _ ≤ |(d*x-shat)+(shat-(b-qhat))|+|qhat-q| := abs_sub ((d*x-shat)+(shat-(b-qhat))) (qhat-q)
      _ ≤ _ := by linarith [abs_add_le (d*x-shat) (shat-(b-qhat))]
  have hstep : growth u (2*n+2) = (1+u)^2*(1+growth u (2*n))-1 := by
    simp only [growth,pow_add]; ring
  have hsmall : growth u 2 ≤ growth u (2*n+2) := growth_mono hu (by omega)
  have hcoef : u*(1+u)+u = growth u 2 := by simp [growth]; ring
  have hmass := mul_le_mul_of_nonneg_left habound (by positivity : 0 ≤ u*(1+u)+u)
  have hnum := mul_le_mul_of_nonneg_left hs hu
  have hb := mul_le_mul_of_nonneg_right hsmall (abs_nonneg b)
  dsimp [MixedError] at hsub
  have hproduct : ((1+u)^2*(1+growth u (2*n))-1)*M =
      growth u (2*n+2)*M := by rw [hstep]
  have hcoefb : (u*(1+u)+u)*|b| ≤ growth u (2*n+2)*|b| := by rw [hcoef]; exact hb
  nlinarith only [htriangle,hdv,hsub,hdot,hmass,hnum,hproduct,hcoefb]

theorem masked_sum {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (∑ k ∈ Finset.range n, entry 0 (A i) k * mask 0 x i k) =
      ∑ j : Fin n, if i.val < j.val then A i j*x j else 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp only [entry,mask,dif_pos j.isLt]
  split_ifs <;> simp_all

theorem masked_mass_le {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    DotAnalysis.dotMass (entry 0 (A i)) (mask 0 x i) n ≤ ∑ j, |A i j*x j| := by
  unfold DotAnalysis.dotMass
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro j _
  simp only [entry,mask,dif_pos j.isLt]
  split_ifs
  · exact le_rfl
  · simpa only [mul_zero,abs_zero] using abs_nonneg (A i j*x j)

theorem upper_row_sum {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (upper : ∀ i j, j.val < i.val → A i j = 0) (i : Fin n) :
    (∑ j, A i j*x j) = A i i*x i +
      ∑ k ∈ Finset.range n, entry 0 (A i) k * mask 0 x i k := by
  rw [masked_sum]
  have split : ∀ j : Fin n, A i j*x j =
      (if j=i then A i i*x i else 0) + (if i.val < j.val then A i j*x j else 0) := by
    intro j
    by_cases heq : j = i
    · subst j; simp
    · have hne : j.val ≠ i.val := fun h => heq (Fin.ext h)
      by_cases hj : i.val < j.val
      · simp [heq,hj]
      · simp [heq,hj,upper i j (by omega)]
  calc
    _ = ∑ j, ((if j=i then A i i*x i else 0) +
        (if i.val < j.val then A i j*x j else 0)) := Finset.sum_congr rfl (fun j _ => split j)
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- The completed solve satisfies a rowwise mixed residual bound. No final row
accuracy assumption is used: `solve_row` and `final_guards` supply it from the loop. -/
theorem solve_residual {n : ℕ} {round : ℝ → ℝ} {P : ℝ → Prop} {u eta : ℝ}
    (hu : 0 ≤ u) (he : 0 ≤ eta)
    (hr : ∀ z, P z → MixedError u eta z (round z))
    (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (upper : ∀ i j, j.val < i.val → A i j = 0) (hg : LoopGuards round P A b)
    (hgamma : (2*n+2 : ℕ)*u < 1) (i : Fin n) :
    |(∑ j, A i j*solveModel round A b j)-b i| ≤
      gamma u (2*n+2) * (|b i|+∑ j, |A i j*solveModel round A b j|) +
        rowFloor u eta n (A i i) := by
  let x := solveModel round A b
  let coeff := entry 0 (A i)
  let tail := mask 0 x i
  let q := ∑ k ∈ Finset.range n, coeff k*tail k
  let qhat := DotAnalysis.roundedDot round coeff tail n
  have guards := final_guards hg i
  have hdot := DotAnalysis.roundedDot_mixed_error hu he round P hr coeff tail n guards.1
  have hq : |q| ≤ DotAnalysis.dotMass coeff tail n := Finset.abs_sum_le_sum_abs _ _
  have roweq : x i = round (round (b i-qhat)/A i i) := by
    simpa only [qhat,coeff,tail,x,solveModel,rowModel,row,dot_model] using
      solve_row 0 (model round).add (model round).mul (fun x y => round (x-y))
        (fun x y => round (x/y)) A b i
  have hb := elimination_residual hu he guards.2.2.1
    (DotAnalysis.dotMass_nonneg coeff tail n) hq hdot
    (hr _ guards.2.1) (hr _ guards.2.2.2)
  rw [← roweq] at hb
  rw [upper_row_sum A x upper i]
  have hmass := masked_mass_le A x i
  have hpow := growth_le_gamma hu (2*n+2) hgamma
  have hmass0 := add_nonneg (abs_nonneg (b i)) (DotAnalysis.dotMass_nonneg coeff tail n)
  have h1 := mul_le_mul_of_nonneg_left hmass (growth_nonneg hu (2*n+2))
  have h2 := mul_le_mul_of_nonneg_right hpow (show 0 ≤ |b i|+∑ j, |A i j*x j| by positivity)
  change |A i i*x i+q-b i| ≤ _
  dsimp [rowFloor]
  change |A i i*x i+q-b i| ≤ gamma u (2*n+2)*(|b i|+∑ j, |A i j*x j|)+_
  dsimp [coeff,tail,q,qhat] at hb h1 hmass0 ⊢
  linarith

/-- Componentwise perturbations of the matrix and RHS, plus a separate absolute
row residual. Zeros in the matrix remain zero under the relative perturbation. -/
def BackwardError {n : ℕ} (beta : ℝ) (floor : Fin n → ℝ)
    (A : Fin n → Fin n → ℝ) (b x : Fin n → ℝ) : Prop :=
  ∃ dA : Fin n → Fin n → ℝ, ∃ db rho : Fin n → ℝ,
    (∀ i, (∑ j, (A i j+dA i j)*x j) = b i+db i+rho i) ∧
    (∀ i j, |dA i j| ≤ beta*|A i j|) ∧
    (∀ i, |db i| ≤ beta*|b i|) ∧ (∀ i, |rho i| ≤ floor i)

def rowCoefficients {n : ℕ} (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (i : Fin n) (k : ℕ) : ℝ := if h : k < n then A i ⟨k,h⟩ else -b i

def rowValues {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : k < n then x ⟨k,h⟩ else 1

theorem augmented_sum {n : ℕ} (A : Fin n → Fin n → ℝ) (b x : Fin n → ℝ) (i : Fin n) :
    (∑ k ∈ Finset.range (n+1), rowCoefficients A b i k*rowValues x k) =
      (∑ j, A i j*x j)-b i := by
  rw [Finset.sum_range_succ,← Fin.sum_univ_eq_sum_range]
  simp [rowCoefficients,rowValues,sub_eq_add_neg]

theorem augmented_mass {n : ℕ} (A : Fin n → Fin n → ℝ) (b x : Fin n → ℝ) (i : Fin n) :
    DotAnalysis.dotMass (rowCoefficients A b i) (rowValues x) (n+1) =
      (∑ j, |A i j*x j|)+|b i| := by
  unfold DotAnalysis.dotMass
  rw [Finset.sum_range_succ,← Fin.sum_univ_eq_sum_range]
  simp [rowCoefficients,rowValues]

/-- Turn row residual inequalities into a conventional matrix/RHS backward
interpretation, reusing the core mixed backward conversion. -/
theorem backward_of_residual {n : ℕ} {beta : ℝ} (hb : 0 ≤ beta)
    (B : Fin n → ℝ) (hB : ∀ i, 0 ≤ B i) (A : Fin n → Fin n → ℝ) (b x : Fin n → ℝ)
    (h : ∀ i, |(∑ j, A i j*x j)-b i| ≤ beta*(|b i|+∑ j, |A i j*x j|)+B i) :
    BackwardError beta B A b x := by
  classical
  have local_backward (i : Fin n) := DotAnalysis.mixedBackwardStable_of_abs hb (hB i)
    (rowCoefficients A b i) (rowValues x) (n+1) 0
    (by simpa [augmented_sum,augmented_mass,add_comm,abs_sub_comm] using h i)
  choose w rho heq hw hrho using local_backward
  refine ⟨(fun i j => w i j-A i j),(fun i => -w i n-b i),-rho,?_,?_,?_,?_⟩
  · intro i
    have sumw : (∑ k ∈ Finset.range n, w i k*rowValues x k) = ∑ j : Fin n, w i j*x j := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp [rowValues]
    have eqi := heq i
    rw [Finset.sum_range_succ,sumw] at eqi
    simp only [rowValues,dif_neg (Nat.lt_irrefl n),mul_one] at eqi
    simp only [Pi.neg_apply]
    have hs : (∑ j, (A i j+(w i j-A i j))*x j) = ∑ j : Fin n, w i j*x j := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hs]
    linarith
  · intro i j
    simpa only [rowCoefficients,dif_pos j.isLt] using hw i j (j.isLt.trans_le (Nat.le_succ n))
  · intro i
    have hi := hw i n (Nat.lt_succ_self n)
    simp only [rowCoefficients,dif_neg (Nat.lt_irrefl n),abs_neg] at hi
    have habs : |-w i n-b i| = |w i n-(-b i)| := by rw [← abs_neg]; congr 1; ring
    rw [habs]
    exact hi
  · intro i
    simpa only [Pi.neg_apply,abs_neg] using hrho i

theorem solve_mixed_backward {n : ℕ} {round : ℝ → ℝ} {P : ℝ → Prop} {u eta : ℝ}
    (hu : 0 ≤ u) (he : 0 ≤ eta)
    (hr : ∀ z, P z → MixedError u eta z (round z))
    (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (upper : ∀ i j, j.val < i.val → A i j = 0) (hg : LoopGuards round P A b)
    (hgamma : (2*n+2 : ℕ)*u < 1) :
    BackwardError (gamma u (2*n+2)) (fun i => rowFloor u eta n (A i i))
      A b (solveModel round A b) := by
  have hbeta : 0 ≤ gamma u (2*n+2) :=
    (growth_nonneg hu _).trans (growth_le_gamma hu _ hgamma)
  exact backward_of_residual hbeta _ (fun i => rowFloor_nonneg hu he n (A i i)) A b _
    (solve_residual hu he hr A b upper hg hgamma)

/-- With a genuine relative law at every visited site the additive residual is
zero. The gamma condition and all pivot/range guards are retained. -/
theorem solve_relative_backward {n : ℕ} {round : ℝ → ℝ} {P : ℝ → Prop} {u : ℝ}
    (hu : 0 ≤ u) (hr : ∀ z, P z → RelativeError u z (round z))
    (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (upper : ∀ i j, j.val < i.val → A i j = 0) (hg : LoopGuards round P A b)
    (hgamma : (2*n+2 : ℕ)*u < 1) :
    BackwardError (gamma u (2*n+2)) (fun _ => 0) A b (solveModel round A b) := by
  have mixed : ∀ z, P z → MixedError u 0 z (round z) :=
    fun z hz => (mixedError_zero_iff hu).mpr (hr z hz)
  simpa [rowFloor,DotAnalysis.dotResidual] using solve_mixed_backward hu (le_refl 0)
    mixed A b upper hg hgamma

/-- Execution and analysis combine without rebuilding the abstract proof for
stored values. The returned real vector is the decoded computed solution. -/
theorem native_mixed_backward {F : Type*} {n : ℕ} {round : ℝ → ℝ} {P : ℝ → Prop}
    (native : Native F round P) {u eta : ℝ} (hu : 0 ≤ u) (he : 0 ≤ eta)
    (hr : ∀ z, P z → MixedError u eta z (round z))
    (a : Fin n → Fin n → F) (rhs : Fin n → F)
    (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (ha : MatrixRep native.exec.decode a A) (hb : FunctionRep native.exec.decode rhs b)
    (upper : ∀ i j, j.val < i.val → A i j = 0) (hg : LoopGuards round P A b)
    (hgamma : (2*n+2 : ℕ)*u < 1) :
    ∃ x : Fin n → ℝ,
      FunctionRep native.exec.decode
        (solve native.zero native.exec.add native.exec.mul native.sub native.div a rhs) x ∧
      BackwardError (gamma u (2*n+2)) (fun i => rowFloor u eta n (A i i)) A b x :=
  ⟨solveModel round A b,native_execution native a rhs A b ha hb hg,
    solve_mixed_backward hu he hr A b upper hg hgamma⟩

/-- A zero mixed floor yields an exact perturbed system. -/
theorem BackwardError.zero {n : ℕ} {beta : ℝ} {A : Fin n → Fin n → ℝ}
    {b x : Fin n → ℝ} (h : BackwardError beta (fun _ => 0) A b x) :
    ∃ dA : Fin n → Fin n → ℝ, ∃ db : Fin n → ℝ,
      (∀ i, (∑ j, (A i j+dA i j)*x j) = b i+db i) ∧
      (∀ i j, |dA i j| ≤ beta*|A i j|) ∧ (∀ i, |db i| ≤ beta*|b i|) := by
  obtain ⟨dA,db,rho,heq,hA,hb,hr⟩ := h
  refine ⟨dA,db,?_,hA,hb⟩
  intro i
  have hz := abs_nonpos_iff.mp (hr i)
  simpa only [hz,add_zero] using heq i

theorem native_relative_backward {F : Type*} {n : ℕ} {round : ℝ → ℝ} {P : ℝ → Prop}
    (native : Native F round P) {u : ℝ} (hu : 0 ≤ u)
    (hr : ∀ z, P z → RelativeError u z (round z))
    (a : Fin n → Fin n → F) (rhs : Fin n → F)
    (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (ha : MatrixRep native.exec.decode a A) (hb : FunctionRep native.exec.decode rhs b)
    (upper : ∀ i j, j.val < i.val → A i j = 0) (hg : LoopGuards round P A b)
    (hgamma : (2*n+2 : ℕ)*u < 1) :
    ∃ x : Fin n → ℝ,
      FunctionRep native.exec.decode
        (solve native.zero native.exec.add native.exec.mul native.sub native.div a rhs) x ∧
      BackwardError (gamma u (2*n+2)) (fun _ => 0) A b x :=
  ⟨solveModel round A b,native_execution native a rhs A b ha hb hg,
    solve_relative_backward hu hr A b upper hg hgamma⟩

end
end PortableTriangular
