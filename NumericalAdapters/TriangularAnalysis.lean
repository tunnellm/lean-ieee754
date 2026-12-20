import NumericalAdapters.ReportedTriangular
import NumericalAdapters.DotAnalysis

/-! Numerical transfer and matrix/RHS backward error for the reported solve.
The model and range condition may vary by site. The stored pivot vector may
come from a preceding computation, with its discrepancy from the target
diagonal accounted for separately from arithmetic underflow. -/
noncomputable section
namespace NumericalAdapters.ReportedTriangular
open Providers Profiles Error DotAnalysis
open scoped BigOperators

variable {n : ℕ}

abbrev Model (n : ℕ) := Site n → ℝ × ℝ → ℝ
abbrev Guard (n : ℕ) := Site n → ℝ × ℝ → Prop

def target {n : ℕ} (s : Site n) (args : ℝ × ℝ) : ℝ :=
  match s.2 with
  | .product _ => Spec.mul args
  | .accumulate _ => Spec.add args
  | .subtract => Spec.sub args
  | .divide => Spec.div args

def DotGuards (masking : Masking) (m : Model n) (g : Guard n)
    (i : Fin n) (a b : ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ j < k, visits masking i.val j →
    g (i, .product j) (a j, b j) ∧
    g (i, .accumulate j) (dot masking m 0 i a b j, m (i, .product j) (a j, b j))

def RowGuards (masking : Masking) (m : Model n) (g : Guard n)
    (a : Fin n → Fin n → ℝ) (rhs pivot x : Fin n → ℝ) (i : Fin n) : Prop :=
  let coeff := entry 0 (a i)
  let xTail := tail 0 x i
  let s := dot masking m 0 i coeff xTail n
  DotGuards masking m g i coeff xTail n ∧
    g (i, .subtract) (rhs i, s) ∧
    pivot i ≠ 0 ∧ g (i, .divide) (m (i, .subtract) (rhs i, s), pivot i)

def LoopGuards (masking : Masking) (m : Model n) (g : Guard n)
    (a : Fin n → Fin n → ℝ) (rhs pivot : Fin n → ℝ) : Prop :=
  ∀ k (h : k < n), RowGuards masking m g a rhs pivot (values masking m 0 a rhs pivot k)
    (rowIndex n k h)

theorem completed_guards {masking : Masking} {m : Model n} {g : Guard n}
    {a : Fin n → Fin n → ℝ} {rhs pivot : Fin n → ℝ}
    (hg : LoopGuards masking m g a rhs pivot) (i : Fin n) :
    RowGuards masking m g a rhs pivot (values masking m 0 a rhs pivot n) i := by
  let k := n - 1 - i.val
  have hk : k < n := by dsimp [k]; omega
  have hi : rowIndex n k hk = i := by apply Fin.ext; dsimp [rowIndex, k]; omega
  have h := hg k hk
  rw [hi] at h
  have ht : tail 0 (values masking m 0 a rhs pivot k) i =
      tail 0 (values masking m 0 a rhs pivot n) i :=
    completed_tail masking m 0 a rhs pivot i
  unfold RowGuards at h ⊢
  rwa [ht] at h

section Transfer
variable {W P : Type*} {decode : W → Option ℝ} {spec : Site n → SiteSpec (W × W) W}
  {ops : Operations decode P spec}

abbrev FiniteProfiles (ops : Operations decode P spec) :=
  ∀ s, (ops s).val.Profile (PairRep decode)

def model (p : FiniteProfiles ops) : Model n := fun s => (p s).model
def guard (p : FiniteProfiles ops) : Guard n := fun s => (p s).guard

theorem entry_rep {zero : W} (hz : decode zero = some 0)
    {a : Fin n → W} {x : Fin n → ℝ} (hx : FunctionRep decode a x) (j : ℕ) :
    decode (entry zero a j) = some (entry 0 x j) := by
  unfold entry
  split
  · exact hx _
  · exact hz

theorem tail_rep {zero : W} (hz : decode zero = some 0)
    {a : Fin n → W} {x : Fin n → ℝ} (hx : FunctionRep decode a x) (i : Fin n) (j : ℕ) :
    decode (tail zero a i j) = some (tail 0 x i j) := by
  unfold tail
  split
  · exact entry_rep hz hx j
  · exact hz

theorem dot_transfer (p : FiniteProfiles ops) {zero : W} (hz : decode zero = some 0)
    (masking : Masking) (i : Fin n) {a b : ℕ → W} {x y : ℕ → ℝ} (k : ℕ)
    (ha : ∀ j < k, visits masking i.val j → decode (a j) = some (x j))
    (hb : ∀ j < k, visits masking i.val j → decode (b j) = some (y j))
    (hg : DotGuards masking (model p) (guard p) i x y k) :
    decode (dot masking (raw ops) zero i a b k) = some (dot masking (model p) 0 i x y k) := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    have hk : k < k+1 := Nat.lt_succ_self k
    have prev := ih (fun j hj => ha j (hj.trans hk)) (fun j hj => hb j (hj.trans hk))
      (fun j hj => hg j (hj.trans hk))
    simp only [dot, Schedule.recurrence, dotStep]
    split
    · rename_i hv
      have hp := (p (i, .product k)).realizes (a k, b k) (x k, y k)
        ⟨ha k hk hv, hb k hk hv⟩ (hg k hk hv).1
      exact (p (i, .accumulate k)).realizes _ _ ⟨prev, hp⟩ (hg k hk hv).2
    · exact prev

theorem row_transfer (p : FiniteProfiles ops) {zero : W} (hz : decode zero = some 0)
    {a : Fin n → Fin n → W} {rhs piv x : Fin n → W}
    {A : Fin n → Fin n → ℝ} {b d y : Fin n → ℝ}
    (ha : MatrixRep decode a A) (hb : FunctionRep decode rhs b)
    (hd : FunctionRep decode piv d) (hx : FunctionRep decode x y) (masking : Masking)
    (i : Fin n) (hg : RowGuards masking (model p) (guard p) A b d y i) :
    decode (row masking (raw ops) zero a rhs piv x i) = some (row masking (model p) 0 A b d y i) := by
  have hdot := dot_transfer p hz masking i n (fun j _ _ => entry_rep hz (ha i) j)
    (fun j _ _ => tail_rep hz hx i j) hg.1
  let dw := dot masking (raw ops) zero i (entry zero (a i)) (tail zero x i) n
  let dy := dot masking (model p) 0 i (entry 0 (A i)) (tail 0 y i) n
  have hsub := (p (i, .subtract)).realizes (rhs i, dw) (b i, dy) ⟨hb i, hdot⟩ hg.2.1
  exact (p (i, .divide)).realizes (raw ops (i, .subtract) (rhs i, dw), piv i)
    (model p (i, .subtract) (b i, dy), d i) ⟨hsub, hd i⟩ hg.2.2.2

theorem transfer (p : FiniteProfiles ops) {zero : W} (hz : decode zero = some 0)
    {a : Fin n → Fin n → W} {rhs piv : Fin n → W}
    {A : Fin n → Fin n → ℝ} {b d : Fin n → ℝ}
    (ha : MatrixRep decode a A) (hb : FunctionRep decode rhs b) (hd : FunctionRep decode piv d)
    (masking : Masking) (hg : LoopGuards masking (model p) (guard p) A b d) :
    FunctionRep decode (run ops masking zero a rhs piv n).log.value
      (values masking (model p) 0 A b d n) := by
  rw [words]
  apply Schedule.recurrence_transfer (guard := fun k x =>
    if hk : k < n then RowGuards masking (model p) (guard p) A b d x (rowIndex n k hk) else True)
  · intro k x y hxy hk
    unfold step
    split
    · rename_i h
      exact StateUpdates.update hxy _ (row_transfer p hz ha hb hd hxy masking _
        (by simpa [h] using hk))
    · exact hxy
  · exact fun _ => hz
  · intro k hk
    simpa [hk, values] using hg k hk

end Transfer

def MixedContracts (m : Model n) (g : Guard n) (u eta : ℝ) : Prop :=
  ∀ s, MixedProfile (target s) (m s) (g s) (fun _ => u) (fun _ => eta)

/-- Dot error for independently selected operations, with skipped columns
contributing zero exact mass and no arithmetic error. -/
theorem dot_error {m : Model n} {g : Guard n} {u eta : ℝ} (hu : 0 ≤ u) (he : 0 ≤ eta)
    (laws : MixedContracts m g u eta) (masking : Masking) (i : Fin n)
    (a : ℕ → ℝ) (x : Fin n → ℝ) (k : ℕ)
    (hg : DotGuards masking m g i a (tail 0 x i) k) :
    |dot masking m 0 i a (tail 0 x i) k - ∑ j ∈ Finset.range k, a j * tail 0 x i j| ≤
      growth u (2*k) * dotMass a (tail 0 x i) k + dotResidual u eta k := by
  let b := tail 0 x i
  change |dot masking m 0 i a b k - ∑ j ∈ Finset.range k, a j * b j| ≤
    growth u (2*k) * dotMass a b k + dotResidual u eta k
  induction k with
  | zero => simp [dot, Schedule.recurrence, dotMass, dotResidual]
  | succ k ih =>
    have prev := ih (fun j hj => hg j (hj.trans (Nat.lt_succ_self k)))
    have hres : dotResidual u eta (k+1) = (1+u)*dotResidual u eta k+(1+u)*eta+eta := by
      rw [dotResidual, geomWeight_succ, dotResidual]
      ring
    have hm := dotMass_nonneg a b k
    have hmass : dotMass a b (k+1) = dotMass a b k + |a k*b k| := by
      simp [dotMass, Finset.sum_range_succ]
    rw [show dot masking m 0 i a b (k+1) =
      dotStep masking m i a b k (dot masking m 0 i a b k) from rfl]
    simp only [dotStep, Finset.sum_range_succ]
    rw [hmass, hres]
    split
    · rename_i hv
      have guards := hg k (Nat.lt_succ_self k) hv
      have hp := (laws (i, .product k)).bound (a k, b k) guards.1
      have hAdd := (laws (i, .accumulate k)).bound
        (dot masking m 0 i a b k, m (i, .product k) (a k,b k)) guards.2
      change MixedError u eta (a k*b k) _ at hp
      change MixedError u eta (_ + _) _ at hAdd
      have hstep := MixedError.add hu prev hp hAdd
      have hmag : |(∑ j ∈ Finset.range k, a j*b j)+a k*b k| ≤ dotMass a b k+|a k*b k| :=
        (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
      have hg1 := growth_mono hu (show 2*k+1 ≤ 2*(k+1) by omega)
      have hg2 := growth_mono hu (show 2 ≤ 2*(k+1) by omega)
      have hid : growth u (2*k+1) = (1+u)*growth u (2*k)+u := by
        simp [growth, pow_succ]; ring
      have hid2 : growth u 2 = (1+u)*u+u := by simp [growth]; ring
      rw [hid] at hg1
      rw [hid2] at hg2
      have mass := mul_le_mul_of_nonneg_right hg1 hm
      have term := mul_le_mul_of_nonneg_right hg2 (abs_nonneg (a k*b k))
      nlinarith [mul_le_mul_of_nonneg_left hmag hu]
    · rename_i hv
      have inactive : ¬ i.val < k := fun hk => hv (Or.inr hk)
      have zeroTerm : b k = 0 := by simp [b, tail, inactive]
      have mass := mul_le_mul_of_nonneg_right (growth_mono hu (show 2*k ≤ 2*(k+1) by omega)) hm
      have floor := dotResidual_nonneg hu he k
      simp only [zeroTerm, mul_zero, add_zero, abs_zero]
      nlinarith [mul_nonneg hu floor, mul_nonneg hu he]

/-- Absolute arithmetic terms of the dot, subtraction and division.
Multiplying the division error back into the row scales its floor by the
magnitude of the pivot actually used. -/
def rowFloor (u eta : ℝ) (n : ℕ) (d : ℝ) : ℝ :=
  (1+u)^2 * dotResidual u eta n + (1+u+|d|)*eta

theorem rowFloor_nonneg {u eta : ℝ} (hu : 0 ≤ u) (he : 0 ≤ eta) (n : ℕ) (d : ℝ) :
    0 ≤ rowFloor u eta n d := by
  unfold rowFloor
  positivity [dotResidual_nonneg hu he n]

-- Scalar elimination estimate adapted from PortableTriangular.
private theorem elimination_residual {u eta b d q qhat shat x M B : ℝ} {n : ℕ}
    (hu : 0 ≤ u) (hd : d ≠ 0)
    (hq : |q| ≤ M) (hdot : |qhat-q| ≤ growth u (2*n)*M+B)
    (hsub : MixedError u eta (b-qhat) shat)
    (hdiv : MixedError u eta (shat/d) x) :
    |d*x+q-b| ≤ growth u (2*n+2) * (|b|+M) + (1+u)^2*B+(1+u+|d|)*eta := by
  have hs : |shat| ≤ (1+u)*|b-qhat|+eta := by
    have h := abs_add_le (shat-(b-qhat)) (b-qhat)
    rw [sub_add_cancel] at h
    dsimp [MixedError] at hsub
    linarith
  have hdv : |d*x-shat| ≤ u*|shat|+|d| * eta := by
    have hm : d*(x-shat/d) = d*x-shat := by field_simp
    calc
      _ = |d| * |x-shat/d| := by rw [← abs_mul, hm]
      _ ≤ |d| * (u*|shat/d|+eta) := mul_le_mul_of_nonneg_left hdiv (abs_nonneg d)
      _ = _ := by rw [abs_div]; field_simp
  have hab : |b-qhat| ≤ |b|+(1+growth u (2*n))*M+B := by
    have h := abs_sub (b-q) (qhat-q)
    rw [show b-q-(qhat-q) = b-qhat by ring] at h
    linarith [abs_sub b q]
  have htriangle : |d*x+q-b| ≤ |d*x-shat|+|shat-(b-qhat)|+|qhat-q| := by
    rw [show d*x+q-b = (d*x-shat)+(shat-(b-qhat))-(qhat-q) by ring]
    linarith [abs_sub ((d*x-shat)+(shat-(b-qhat))) (qhat-q),
      abs_add_le (d*x-shat) (shat-(b-qhat))]
  have hstep : growth u (2*n+2) = (1+u)^2*(1+growth u (2*n))-1 := by
    simp only [growth, pow_add]; ring
  have hcoef : u*(1+u)+u = growth u 2 := by simp [growth]; ring
  have hcoefb : (u*(1+u)+u)*|b| ≤ growth u (2*n+2)*|b| := by
    rw [hcoef]
    exact mul_le_mul_of_nonneg_right (growth_mono hu (by omega)) (abs_nonneg b)
  have hmass := mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ u*(1+u)+u)
  have hnum := mul_le_mul_of_nonneg_left hs hu
  have hproduct : ((1+u)^2*(1+growth u (2*n))-1)*M = growth u (2*n+2)*M := by rw [hstep]
  dsimp [MixedError] at hsub
  nlinarith only [htriangle, hdv, hsub, hdot, hmass, hnum, hproduct, hcoefb]

private theorem masked_mass_le (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    dotMass (entry 0 (A i)) (tail 0 x i) n ≤ ∑ j, |A i j*x j| := by
  unfold dotMass
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro j _
  simp only [tail, entry, j.isLt, dite_true]
  split
  · exact le_rfl
  · simpa only [mul_zero, abs_zero] using abs_nonneg (A i j*x j)

private theorem upper_row_sum (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (upper : ∀ i j, j.val < i.val → A i j = 0) (i : Fin n) :
    (∑ j, A i j*x j) = A i i*x i + ∑ k ∈ Finset.range n, entry 0 (A i) k * tail 0 x i k := by
  rw [← Fin.sum_univ_eq_sum_range]
  have split : ∀ j : Fin n, A i j*x j =
      (if j=i then A i i*x i else 0) + entry 0 (A i) j.val * tail 0 x i j.val := by
    intro j
    by_cases heq : j = i
    · subst j; simp [entry, tail]
    · have hne : j.val ≠ i.val := fun h => heq (Fin.ext h)
      by_cases hj : i.val < j.val
      · simp [heq, hj, entry, tail]
      · simp [heq, hj, entry, tail, upper i j (by omega)]
  calc
    _ = ∑ j, ((if j=i then A i i*x i else 0) + entry 0 (A i) j.val * tail 0 x i j.val) :=
      Finset.sum_congr rfl (fun j _ => split j)
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- Add the discrepancy of a previously computed pivot to the arithmetic
floor. The result reduces to `rowFloor` when that pivot represents the
target diagonal entry exactly. -/
def residualFloor (u eta : ℝ) (A : Fin n → Fin n → ℝ) (d x : Fin n → ℝ) (i : Fin n) : ℝ :=
  rowFloor u eta n (d i) + |A i i - d i| * |x i|

theorem residual {masking : Masking} {m : Model n} {g : Guard n} {u eta : ℝ}
    (hu : 0 ≤ u) (he : 0 ≤ eta) (laws : MixedContracts m g u eta)
    (A : Fin n → Fin n → ℝ) (b d : Fin n → ℝ)
    (upper : ∀ i j, j.val < i.val → A i j = 0) (hg : LoopGuards masking m g A b d)
    (size : ((2*n+2 : ℕ) : ℝ)*u < 1) (i : Fin n) :
    let x := values masking m 0 A b d n
    |(∑ j, A i j*x j)-b i| ≤ gamma u (2*n+2) * (|b i|+∑ j, |A i j*x j|) +
      residualFloor u eta A d x i := by
  let x := values masking m 0 A b d n
  let a := entry 0 (A i)
  let t := tail 0 x i
  let q := ∑ k ∈ Finset.range n, a k*t k
  let s := dot masking m 0 i a t n
  let v := m (i, .subtract) (b i,s)
  have h := completed_guards hg i
  have hdot := dot_error hu he laws masking i a x n h.1
  have hq : |q| ≤ dotMass a t n := Finset.abs_sum_le_sum_abs _ _
  have hs : MixedError u eta (b i-s) v := (laws (i, .subtract)).bound _ h.2.1
  have hd : MixedError u eta (v/d i) (x i) := by
    change MixedError u eta (v/d i) (values masking m 0 A b d n i)
    rw [completed_row masking m 0 A b d i]
    exact (laws (i, .divide)).bound _ h.2.2.2
  have hsolve := elimination_residual hu h.2.2.1 hq hdot hs hd
  have hmass := mul_le_mul_of_nonneg_left (masked_mass_le A x i) (growth_nonneg hu (2*n+2))
  have hgamma := mul_le_mul_of_nonneg_right (growth_le_gamma hu (2*n+2) size)
    (show 0 ≤ |b i|+∑ j, |A i j*x j| by positivity)
  change |(∑ j, A i j*x j)-b i| ≤ _
  rw [upper_row_sum A x upper i]
  change |A i i*x i+q-b i| ≤ _
  have htriangle : |A i i*x i+q-b i| ≤ |d i*x i+q-b i|+|A i i-d i| * |x i| := by
    rw [← abs_mul, show A i i*x i+q-b i = (d i*x i+q-b i)+(A i i-d i)*x i by ring]
    exact abs_add_le _ _
  change |A i i*x i+q-b i| ≤ gamma u (2*n+2) * (|b i|+∑ j, |A i j*x j|) +
    (rowFloor u eta n (d i) + |A i i-d i| * |x i|)
  unfold rowFloor
  change growth u (2*n+2) * dotMass a t n ≤ _ at hmass
  linarith only [htriangle, hsolve, hmass, hgamma]

/-- Componentwise matrix and RHS perturbations with a separate absolute
residual for each row. Every structural zero stays zero. -/
def BackwardError (beta : ℝ) (floor : Fin n → ℝ)
    (A : Fin n → Fin n → ℝ) (b x : Fin n → ℝ) : Prop :=
  ∃ dA : Fin n → Fin n → ℝ, ∃ db rho : Fin n → ℝ,
    (∀ i, (∑ j, (A i j+dA i j)*x j) = b i+db i+rho i) ∧
    (∀ i j, |dA i j| ≤ beta*|A i j|) ∧
    (∀ i, |db i| ≤ beta*|b i|) ∧ (∀ i, |rho i| ≤ floor i)

/-- Use the existing dot-product backward conversion on each augmented row
`(Aᵢ, -bᵢ)` and vector `(x, 1)`. -/
theorem backward_of_residual {beta : ℝ} (hb : 0 ≤ beta)
    (B : Fin n → ℝ) (hB : ∀ i, 0 ≤ B i) (A : Fin n → Fin n → ℝ) (b x : Fin n → ℝ)
    (h : ∀ i, |(∑ j, A i j*x j)-b i| ≤ beta*(|b i|+∑ j, |A i j*x j|)+B i) :
    BackwardError beta B A b x := by
  classical
  let coeff (i : Fin n) := entry (-b i) (A i)
  let factors := entry 1 x
  have sum_prefix (w : ℕ → ℝ) :
      (∑ k ∈ Finset.range n, w k*factors k) = ∑ j : Fin n, w j*x j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [factors, entry]
  have sum_last (w : ℕ → ℝ) :
      (∑ k ∈ Finset.range (n+1), w k*factors k) = (∑ j : Fin n, w j*x j)+w n := by
    rw [Finset.sum_range_succ, sum_prefix]
    simp [factors, entry]
  have mass (i : Fin n) : dotMass (coeff i) factors (n+1) = |b i|+(∑ j, |A i j*x j|) := by
    unfold dotMass
    rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
    simp [coeff, factors, entry, add_comm]
  have local_backward (i : Fin n) := mixedBackwardStable_of_abs hb (hB i) (coeff i) factors (n+1) 0
    (by
      rw [sum_last, mass, abs_sub_comm, sub_zero]
      simpa [coeff, entry, ← sub_eq_add_neg] using h i)
  choose w rho heq hw hrho using local_backward
  refine ⟨(fun i j => w i j-A i j),(fun i => -w i n-b i),-rho,?_,?_,?_,?_⟩
  · intro i
    have eqi := heq i
    rw [sum_last] at eqi
    have hs : (∑ j, (A i j+(w i j-A i j))*x j) = ∑ j : Fin n, w i j*x j := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hs]
    change _ = b i + (-w i n-b i) + -rho i
    linarith
  · intro i j
    simpa [coeff, entry] using hw i j (j.isLt.trans_le (Nat.le_succ n))
  · intro i
    have hi := hw i n (Nat.lt_succ_self n)
    simp [coeff, entry] at hi
    have habs : |-w i n-b i| = |w i n-(-b i)| := by rw [← abs_neg]; congr 1; ring
    rw [habs]
    simpa using hi
  · intro i
    simpa only [Pi.neg_apply, abs_neg] using hrho i

theorem BackwardError.zero {beta : ℝ} {A : Fin n → Fin n → ℝ}
    {b x : Fin n → ℝ} (h : BackwardError beta (fun _ => 0) A b x) :
    ∃ dA : Fin n → Fin n → ℝ, ∃ db : Fin n → ℝ,
      (∀ i, (∑ j, (A i j+dA i j)*x j) = b i+db i) ∧
      (∀ i j, |dA i j| ≤ beta*|A i j|) ∧ (∀ i, |db i| ≤ beta*|b i|) := by
  obtain ⟨dA, db, rho, heq, hA, hb, hr⟩ := h
  exact ⟨dA, db, fun i => by simpa only [abs_nonpos_iff.mp (hr i), add_zero] using heq i, hA, hb⟩

variable {W P : Type*} {decode : W → Option ℝ} {spec : Site n → SiteSpec (W × W) W}
  {ops : Operations decode P spec}

/-- The reported run gives one decoded vector, a sticky report relative to
the predicates at the actual words, and a backward interpretation of the
entire matrix equation. -/
theorem backward (p : FiniteProfiles ops) {zero : W} (hz : decode zero = some 0)
    (masking : Masking) (reader : Observation.Reader W P decode) (initial : FlagSet)
    {a : Fin n → Fin n → W} {rhs piv : Fin n → W}
    {A : Fin n → Fin n → ℝ} {b d : Fin n → ℝ}
    (ha : MatrixRep decode a A) (hb : FunctionRep decode rhs b) (hd : FunctionRep decode piv d)
    (upper : ∀ i j, j.val < i.val → A i j = 0)
    (hg : LoopGuards masking (model p) (guard p) A b d)
    {u eta : ℝ} (hu : 0 ≤ u) (he : 0 ≤ eta) (laws : MixedContracts (model p) (guard p) u eta)
    (size : ((2*n+2 : ℕ) : ℝ)*u < 1) :
    let r := run ops masking zero a rhs piv n
    Reports (some (Logged.finish initial r.log)) (fun f => initial f = true ∨
      ∃ e ∈ r.log.sites, (spec e.site.site).raised e.site.operands e.site.word f) ∧
    ∃ x : Fin n → ℝ, (∀ i, (outcome r reader initial i).finiteOnly = some (x i)) ∧
      BackwardError (gamma u (2*n+2)) (residualFloor u eta A d x) A b x := by
  refine ⟨(reports ops masking zero a rhs piv n initial).2, values masking (model p) 0 A b d n,
    fun i => ?_, ?_⟩
  · rw [outcome_finite]
    exact transfer p hz ha hb hd masking hg i
  · have hbeta := (growth_nonneg hu _).trans (growth_le_gamma hu (2*n+2) size)
    apply backward_of_residual hbeta
    · intro i
      exact add_nonneg (rowFloor_nonneg hu he _ _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · exact residual hu he laws A b d upper hg size

/-- A zero arithmetic floor and exact diagonal pivots yield an exact perturbed
system. Both the true relative law and the visited range guards are required. -/
theorem relative_backward (p : FiniteProfiles ops) {zero : W} (hz : decode zero = some 0)
    (masking : Masking) (reader : Observation.Reader W P decode) (initial : FlagSet)
    {a : Fin n → Fin n → W} {rhs : Fin n → W}
    {A : Fin n → Fin n → ℝ} {b : Fin n → ℝ}
    (ha : MatrixRep decode a A) (hb : FunctionRep decode rhs b)
    (upper : ∀ i j, j.val < i.val → A i j = 0)
    (hg : LoopGuards masking (model p) (guard p) A b (fun i => A i i))
    {u : ℝ} (hu : 0 ≤ u)
    (laws : ∀ s, RelativeProfile (target s) (model p s) (guard p s) (fun _ => u))
    (size : ((2*n+2 : ℕ) : ℝ)*u < 1) :
    let r := run ops masking zero a rhs (fun i => a i i) n
    ∃ x : Fin n → ℝ, (∀ i, (outcome r reader initial i).finiteOnly = some (x i)) ∧
      BackwardError (gamma u (2*n+2)) (fun _ => 0) A b x := by
  have mixed : MixedContracts (model p) (guard p) u 0 :=
    fun s => ⟨fun args h => (mixedError_zero_iff hu).mpr ((laws s).bound args h)⟩
  obtain ⟨_, x, hx, h⟩ := backward p hz masking reader initial ha hb (fun i => ha i i)
    upper hg hu le_rfl mixed size
  have floor : residualFloor u 0 A (fun i => A i i) x = fun _ => 0 := by
    funext i
    simp [residualFloor, rowFloor, dotResidual]
  exact ⟨x, hx, floor ▸ h⟩

end NumericalAdapters.ReportedTriangular
