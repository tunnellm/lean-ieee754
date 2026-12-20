import NumericalAdapters.SequentialDot
import NumericalAdapters.ComponentBudgets
import NumericalAdapters.Division
import NumericalAdapters.SquareRoot
import NumericalAdapters.ScalarProfiles
import NumericalAdapters.Providers

/-! First-product dot, sum-of-squares norm and computed-norm normalization.
Budgets retain the local allowances at computed operands without replacing the
chosen schedule by a different reduction or a scaled norm algorithm. -/
noncomputable section
namespace NumericalAdapters.VectorKernels
open Error Profiles Reduction
open scoped BigOperators

def foldBudget {ι : Type*} (add : ℝ → ℝ → ℝ) (product : ι → ℝ)
    (productBudget : ι → ℝ) (siteBudget : ℝ → ι → ℝ) (s : ℝ) : List ι → ℝ
  | [] => 0
  | i::is => productBudget i + siteBudget s i +
      foldBudget add product productBudget siteBudget (add s (product i)) is

theorem fold_bound {ι : Type*} (add : ℝ → ℝ → ℝ) (product exact : ι → ℝ)
    (productBudget : ι → ℝ) (siteBudget : ℝ → ι → ℝ) (guard : ℝ → ι → Prop)
    (hp : ∀ i, |product i - exact i| ≤ productBudget i)
    (hs : ∀ s i, guard s i → |add s (product i) - (s+product i)| ≤ siteBudget s i)
    (is : List ι) (s t : ℝ)
    (hg : FoldGuards (fun s i => add s (product i)) guard s is) :
    |is.foldl (fun s i => add s (product i)) s - is.foldl (fun t i => t+exact i) t| ≤
      |s-t| + foldBudget add product productBudget siteBudget s is := by
  induction is generalizing s t with
  | nil => simp [foldBudget]
  | cons i is ih =>
    have localError : MixedError 0 (siteBudget s i) (s+product i) (add s (product i)) := by
      simpa [MixedError] using hs s i hg.1
    have hb := MixedError.add (a := t) (b := exact i) (by norm_num : (0 : ℝ) ≤ 0)
      (le_refl |s-t|) (hp i) localError
    have stepBound : |add s (product i) - (t+exact i)| ≤
        |s-t| + productBudget i + siteBudget s i := by simpa using hb
    calc
      _ ≤ |add s (product i) - (t+exact i)| +
          foldBudget add product productBudget siteBudget (add s (product i)) is :=
        ih _ _ hg.2
      _ ≤ (|s-t| + productBudget i + siteBudget s i) +
          foldBudget add product productBudget siteBudget (add s (product i)) is :=
        add_le_add stepBound (le_refl _)
      _ = _ := by simp only [foldBudget]; ring

def dotBudget (model : ScalarModel) (uAdd etaAdd uMul etaMul : ℝ) :
    (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _ => 0
  | n+1, x, y => uMul*|x 0*y 0| +etaMul +
      foldBudget model.add (fun i : Fin n => model.mul (x i.succ) (y i.succ))
        (fun i => uMul*|x i.succ*y i.succ| +etaMul)
        (fun s i => uAdd*|s+model.mul (x i.succ) (y i.succ)| +etaAdd)
        (model.mul (x 0) (y 0)) (List.finRange n)

private theorem fold_add {ι : Type*} (xs : List ι) (f : ι → ℝ) (s : ℝ) :
    xs.foldl (fun t i => t+f i) s = s + (xs.map f).sum := by
  induction xs generalizing s with
  | nil => simp
  | cons i is ih => simp [List.foldl_cons,ih,add_assoc]

theorem exact_dot (n : ℕ) (x y : Fin n → ℝ) :
    sequentialDot 0 (·+·) (·*·) n x y = ∑ i, x i*y i := by
  cases n with
  | zero => simp [sequentialDot]
  | succ n =>
    rw [sequentialDot,Fin.foldl_eq_foldl_finRange,fold_add]
    rw [Fin.sum_univ_succ,Fin.sum_univ_def]

theorem dot_error {model : ScalarModel} {guards : ScalarGuards}
    {uAdd etaAdd uMul etaMul : ℝ}
    (h : MixedContracts model guards uAdd etaAdd uMul etaMul)
    (n : ℕ) (x y : Fin n → ℝ) (hg : DotGuards model guards n x y) :
    |sequentialDot 0 model.add model.mul n x y - ∑ i, x i*y i| ≤
      dotBudget model uAdd etaAdd uMul etaMul n x y := by
  rw [← exact_dot]
  cases n with
  | zero => simp [sequentialDot,dotBudget]
  | succ n =>
    simp only [sequentialDot,Fin.foldl_eq_foldl_finRange]
    have hb := fold_bound model.add
      (fun i : Fin n => model.mul (x i.succ) (y i.succ))
      (fun i => x i.succ*y i.succ)
      (fun i => uMul*|x i.succ*y i.succ| +etaMul)
      (fun s i => uAdd*|s+model.mul (x i.succ) (y i.succ)| +etaAdd)
      (fun s i => guards.add s (model.mul (x i.succ) (y i.succ)))
      (fun i => h.mul _ _ (hg.1 i.succ)) (fun s i hi => h.add _ _ hi)
      (List.finRange n) (model.mul (x 0) (y 0)) (x 0*y 0) hg.2
    exact hb.trans (add_le_add (h.mul _ _ (hg.1 0)) (le_refl _))

theorem dot_execution {F : Type} {exec : ScalarExecution F} {model : ScalarModel}
    {guards : ScalarGuards} {uAdd etaAdd uMul etaMul : ℝ}
    (hr : RealizesOn exec model guards)
    (he : MixedContracts model guards uAdd etaAdd uMul etaMul)
    {zero : F} (hz : exec.decode zero = some 0) (n : ℕ)
    (a b : Fin n → F) (x y : Fin n → ℝ)
    (hx : FunctionRep exec.decode a x) (hy : FunctionRep exec.decode b y)
    (hg : DotGuards model guards n x y) :
    ∃ s, exec.decode (sequentialDot zero exec.add exec.mul n a b) = some s ∧
      |s-∑ i, x i*y i| ≤ dotBudget model uAdd etaAdd uMul etaMul n x y :=
  ⟨_,sequentialDot_transfer hr hz n a b x y hx hy hg,dot_error he n x y hg⟩

/-- Transport through the exact square root uses explicit positive margins. -/
theorem sqrt_transport {s q B mu : ℝ} (hm : 0 < mu)
    (hs : mu^2 ≤ s) (hq : mu^2 ≤ q) (he : |s-q| ≤ B) :
    |Real.sqrt s - Real.sqrt q| ≤ B/(2*mu) := by
  have hs0 : 0 ≤ s := (sq_nonneg mu).trans hs
  have hq0 : 0 ≤ q := (sq_nonneg mu).trans hq
  have sl := Real.le_sqrt_of_sq_le hs
  have ql := Real.le_sqrt_of_sq_le hq
  have den : 0 < Real.sqrt s + Real.sqrt q := by linarith
  have identity : (Real.sqrt s - Real.sqrt q)*(Real.sqrt s+Real.sqrt q) = s-q := by
    nlinarith [Real.sq_sqrt hs0,Real.sq_sqrt hq0]
  have hb : |Real.sqrt s-Real.sqrt q| *(2*mu) ≤ B := by
    calc
      _ ≤ |Real.sqrt s-Real.sqrt q| *(Real.sqrt s+Real.sqrt q) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |s-q| := by rw [← abs_of_pos den,← abs_mul,identity]
      _ ≤ B := he
  exact (le_div_iff₀ (by positivity)).mpr hb

theorem norm_error {s q r B mu u eta : ℝ} (hm : 0 < mu)
    (hs : mu^2 ≤ s) (hq : mu^2 ≤ q) (hd : |s-q| ≤ B)
    (hr : MixedError u eta (Real.sqrt s) r) :
    |r-Real.sqrt q| ≤ u*|Real.sqrt s| +eta+B/(2*mu) := by
  calc
    _ ≤ |r-Real.sqrt s| +|Real.sqrt s-Real.sqrt q| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (r-Real.sqrt s) (Real.sqrt s-Real.sqrt q)
    _ ≤ _ := add_le_add hr (sqrt_transport hm hs hq hd)

theorem normalization_error {x norm computedNorm r normError mu u eta : ℝ}
    (hn : norm ≠ 0) (hm : 0 < mu) (hl : mu ≤ |computedNorm|)
    (he : |computedNorm-norm| ≤ normError)
    (hr : MixedError u eta (x/computedNorm) r) :
    |r-x/norm| ≤ u*|x/computedNorm| +eta+|x| *normError/(mu*|norm|) := by
  simpa using Division.mixed_quotient_transport hn hm hl
    (x := x) (xh := x) (y := norm) (yh := computedNorm) (z := r)
    (epsx := 0) (by simp) he hr

def normRun {F : Type*} (zero : F) (add mul : F → F → F) (sqrt : F → F)
    (n : ℕ) (a : Fin n → F) : F := sqrt (sequentialDot zero add mul n a a)

theorem norm_execution {F : Type} {exec : ScalarExecution F} {model : ScalarModel}
    {guards : ScalarGuards} {uAdd etaAdd uMul etaMul uRoot etaRoot mu : ℝ}
    (hr : RealizesOn exec model guards)
    (he : MixedContracts model guards uAdd etaAdd uMul etaMul)
    (sqrt : Providers.Unary exec.decode)
    (hsqrt : MixedProfile Real.sqrt sqrt.model sqrt.guard (fun _ => uRoot) (fun _ => etaRoot))
    {zero : F} (hz : exec.decode zero = some 0) (n : ℕ)
    (a : Fin n → F) (x : Fin n → ℝ) (hx : FunctionRep exec.decode a x)
    (hg : DotGuards model guards n x x)
    (groot : sqrt.guard (sequentialDot 0 model.add model.mul n x x))
    (hmu : 0 < mu) (hs : mu^2 ≤ sequentialDot 0 model.add model.mul n x x)
    (hq : mu^2 ≤ ∑ i, x i*x i) :
    exec.decode (normRun zero exec.add exec.mul sqrt.run n a) =
        some (sqrt.model (sequentialDot 0 model.add model.mul n x x)) ∧
      |sqrt.model (sequentialDot 0 model.add model.mul n x x) - Real.sqrt (∑ i, x i*x i)| ≤
        uRoot*|Real.sqrt (sequentialDot 0 model.add model.mul n x x)| + etaRoot +
          dotBudget model uAdd etaAdd uMul etaMul n x x/(2*mu) :=
  ⟨sqrt.realizes _ _ (sequentialDot_transfer hr hz n a a x x hx hx hg) groot,
    norm_error hmu hs hq (dot_error he n x x hg) (hsqrt.bound _ groot)⟩

def componentBudget (u eta : ℝ × ℝ → ℝ)
    (x norm computedNorm normError mu : ℝ) : ℝ :=
  u (x,computedNorm)*|x/computedNorm| + eta (x,computedNorm) +
    |x| * normError/(mu*|norm|)

/-- Compose any represented norm certificate with actual rounded divisions.
The certificate may be supplied by `norm_execution`; it is not a claim that an
arbitrary computed norm is accurate, nonzero or safely separated from zero. -/
theorem normalization_execution {F : Type*} {decode : F → Option ℝ}
    (div : Providers.Binary decode) (u eta : ℝ × ℝ → ℝ)
    (law : MixedProfile Providers.Spec.div div.model div.guard u eta)
    (n : ℕ) (a : Fin n → F) (x : Fin n → ℝ) (hx : FunctionRep decode a x)
    (storedNorm : F) {norm computedNorm normError mu : ℝ}
    (hnative : decode storedNorm = some computedNorm)
    (hn : norm ≠ 0) (hm : 0 < mu) (hl : mu ≤ |computedNorm|)
    (he : |computedNorm-norm| ≤ normError) (hg : ∀ i, div.guard (x i,computedNorm)) :
    ∃ z : Fin n → ℝ,
      FunctionRep decode (fun i => div.run (a i,storedNorm)) z ∧
      (∀ i, |z i-x i/norm| ≤ componentBudget u eta (x i) norm computedNorm normError mu) ∧
      ‖WithLp.toLp 2 (fun i => z i-x i/norm)‖ ≤
        Real.sqrt (∑ i, componentBudget u eta (x i) norm computedNorm normError mu ^ 2) := by
  let z := fun i => div.model (x i,computedNorm)
  have hb : ∀ i, |z i-x i/norm| ≤ componentBudget u eta (x i) norm computedNorm normError mu :=
    fun i => normalization_error hn hm hl he (law.bound _ (hg i))
  refine ⟨z,fun i => div.realizes (a i,storedNorm) (x i,computedNorm) ⟨hx i,hnative⟩ (hg i),hb,?_⟩
  exact ComponentBudgets.norm_two _ _ (fun i => by simpa using hb i)

theorem relative_contracts {model : ScalarModel} {guards : ScalarGuards} {uAdd uMul : ℝ}
    (h : RelativeContracts model guards uAdd uMul) :
    MixedContracts model guards uAdd 0 uMul 0 := by
  constructor
  · intro x y hg
    simpa [MixedError] using relative_abs_bound (h.add x y hg)
  · intro x y hg
    simpa [MixedError] using relative_abs_bound (h.mul x y hg)

end NumericalAdapters.VectorKernels
