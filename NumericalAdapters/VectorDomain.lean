import NumericalAdapters.VectorKernels
import NumericalAdapters.RangeInvariants

/-! A bounded positive-vector domain for the naive norm/normalization schedule.
The provider supplies coverage of fixed operand boxes. Initialization and
preservation prove those boxes at each computed intermediate. -/
noncomputable section
namespace NumericalAdapters.VectorDomain
open Error Profiles Providers Reduction Normality

structure Small (u eta : ℝ) : Prop where
  unit_nonneg : 0 ≤ u
  unit_cap : u ≤ 1/1000
  floor_nonneg : 0 ≤ eta
  floor_cap : eta ≤ 1/1000

structure GuardBox {F : Type*} {decode : F → Option ℝ}
    (g : ScalarGuards) (sqrt : Unary decode) (div : Binary decode) : Prop where
  mul : ∀ x y, (1 ≤ x ∧ x ≤ 2) → (1 ≤ y ∧ y ≤ 2) → g.mul x y
  add : ∀ s p, (1/2 ≤ s ∧ s ≤ 32) → (1/2 ≤ p ∧ p ≤ 5) → g.add s p
  root : ∀ s, (1/2 ≤ s ∧ s ≤ 32) → sqrt.guard s
  divide : ∀ x r, (1 ≤ x ∧ x ≤ 2) → (1/2 ≤ r ∧ r ≤ 7) → div.guard (x,r)

theorem local_cap {u eta z r M : ℝ} (small : Small u eta)
    (hz : |z| ≤ M) (he : MixedError u eta z r) : |r-z| ≤ (M+1)/1000 := by
  have hp := mul_le_mul small.unit_cap hz (abs_nonneg z) (by norm_num : (0 : ℝ) ≤ 1/1000)
  exact he.trans (by nlinarith [small.floor_cap])

theorem product_interval {x y : ℝ} (hx : 1 ≤ x ∧ x ≤ 2) (hy : 1 ≤ y ∧ y ≤ 2) :
    1 ≤ x*y ∧ x*y ≤ 4 := by
  constructor
  · simpa using mul_le_mul hx.1 hy.1 (by norm_num : (0 : ℝ) ≤ 1) (by linarith [hx.1])
  · have h := mul_le_mul hx.2 hy.2 (by linarith [hy.1]) (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at h
    exact h

theorem rounded_product {u eta x y p : ℝ} (small : Small u eta)
    (hx : 1 ≤ x ∧ x ≤ 2) (hy : 1 ≤ y ∧ y ≤ 2) (he : MixedError u eta (x*y) p) :
    1/2 ≤ p ∧ p ≤ 5 := by
  have hp := product_interval hx hy
  have hb := local_cap small (show |x*y| ≤ 4 by rw [abs_of_nonneg (by linarith)]; exact hp.2) he
  have hab := abs_le.mp hb
  constructor <;> linarith

def Invariant (k : ℕ) (s : ℝ) : Prop := 1/2 ≤ s ∧ s ≤ 5+6*(k : ℝ)

theorem preserve {u eta s p r : ℝ} {k : ℕ} (small : Small u eta)
    (hk : k < 4) (hs : Invariant k s) (hp : 1/2 ≤ p ∧ p ≤ 5)
    (he : MixedError u eta (s+p) r) : Invariant (k+1) r := by
  have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
  have hs' : s ≤ 23 := by dsimp [Invariant] at hs; nlinarith [hs.2]
  have hpos : 0 ≤ s+p := by linarith [hs.1,hp.1]
  have hb := local_cap small (show |s+p| ≤ 37 by rw [abs_of_nonneg hpos]; linarith [hp.2]) he
  have hab := abs_le.mp hb
  dsimp [Invariant] at hs ⊢
  push_cast
  constructor <;> linarith [hs.1,hs.2,hp.1,hp.2]

theorem dot_domain {F : Type*} {decode : F → Option ℝ} {model : ScalarModel}
    {g : ScalarGuards} {sqrt : Unary decode} {div : Binary decode} {u eta : ℝ}
    (small : Small u eta) (box : GuardBox g sqrt div)
    (he : MixedContracts model g u eta u eta) {n : ℕ} (hn : n ≤ 4)
    (x : Fin (n+1) → ℝ) (hx : ∀ i, 1 ≤ x i ∧ x i ≤ 2) :
    DotGuards model g (n+1) x x ∧
      1/2 ≤ sequentialDot 0 model.add model.mul (n+1) x x ∧
      sequentialDot 0 model.add model.mul (n+1) x x ≤ 29 := by
  have hp : ∀ i, 1/2 ≤ model.mul (x i) (x i) ∧ model.mul (x i) (x i) ≤ 5 :=
    fun i => rounded_product small (hx i) (hx i) (he.mul _ _ (box.mul _ _ (hx i) (hx i)))
  have init : Invariant 0 (model.mul (x 0) (x 0)) := by simpa [Invariant] using hp 0
  have hf := foldGuards_of_bounded_invariant
    (P := Invariant) (input := fun _ : Fin n => True) (limit := 4)
    (step := fun s i => model.add s (model.mul (x i.succ) (x i.succ)))
    (guard := fun s i => g.add s (model.mul (x i.succ) (x i.succ)))
    (fun k s i hk _ hs => by
      have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
      have upper : s ≤ 32 := by dsimp [Invariant] at hs; nlinarith [hs.2]
      have guard := box.add _ _ ⟨hs.1,upper⟩ (hp i.succ)
      exact ⟨guard,preserve small hk hs (hp i.succ) (he.add _ _ guard)⟩)
    (bs := List.finRange n) (fun _ _ => trivial) (n := 0)
    (s := model.mul (x 0) (x 0)) (by simpa using hn) init
  have out : Invariant n (sequentialDot 0 model.add model.mul (n+1) x x) := by
    simpa only [sequentialDot,Fin.foldl_eq_foldl_finRange,List.length_finRange,Nat.zero_add] using hf.2
  have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  exact ⟨⟨fun i => box.mul _ _ (hx i) (hx i),hf.1⟩,out.1,
    by dsimp [Invariant] at out; nlinarith [out.2]⟩

theorem root_bounds {F : Type*} {decode : F → Option ℝ}
    {sqrt : Unary decode} {u eta s : ℝ} (small : Small u eta)
    (he : MixedProfile Real.sqrt sqrt.model sqrt.guard (fun _ => u) (fun _ => eta))
    (hg : sqrt.guard s) (hs : 1/2 ≤ s ∧ s ≤ 32) :
    (7/10 ≤ Real.sqrt s ∧ Real.sqrt s ≤ 6) ∧
      1/2 ≤ sqrt.model s ∧ sqrt.model s ≤ 7 := by
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have lower : 7/10 ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (by nlinarith [hs.1])
  have upper : Real.sqrt s ≤ 6 := by nlinarith [Real.sq_sqrt hs0,Real.sqrt_nonneg s,hs.2]
  have hb := local_cap small
    (show |Real.sqrt s| ≤ 6 by rwa [abs_of_nonneg (Real.sqrt_nonneg s)]) (he.bound s hg)
  have hab := abs_le.mp hb
  exact ⟨⟨lower,upper⟩,by linarith,by linarith⟩

theorem quotient_interval {x r : ℝ} (hx : 1 ≤ x ∧ x ≤ 2) (hr : 1/2 ≤ r ∧ r ≤ 7) :
    1/7 ≤ x/r ∧ x/r ≤ 4 := by
  have positive : 0 < r := by linarith [hr.1]
  constructor
  · apply (le_div_iff₀ positive).mpr
    nlinarith [hx.1,hr.2]
  · apply (div_le_iff₀ positive).mpr
    nlinarith [hx.2,hr.1]

theorem normal_input {minimum threshold z : ℝ} (hm : minimum ≤ 1/8)
    (ht : 64 < threshold) (hz : 1/8 ≤ z ∧ z ≤ 64) : RoundingInput minimum threshold z := by
  have hp : 0 ≤ z := by linarith [hz.1]
  exact RangeInvariants.rounding_input_of_bounds (Or.inr (by rw [abs_of_nonneg hp]; linarith [hz.1]))
    (by rw [abs_of_nonneg hp]; linarith [hz.2])

def separatedGuards (g : ScalarGuards) : ScalarGuards where
  add := fun x y => g.add x y ∧ 1/8 ≤ |x+y| ∧ |x+y| ≤ 64
  mul := fun x y => g.mul x y ∧ 1/8 ≤ |x*y| ∧ |x*y| ≤ 64

theorem separated_contracts {model : ScalarModel} {g : ScalarGuards} {u eta : ℝ}
    (small : Small u eta) (he : MixedContracts model g u eta u eta) :
    RelativeContracts model (separatedGuards g) (u+8*eta) (u+8*eta) := by
  have convertError : ∀ {x y : ℝ}, 1/8 ≤ |x| → MixedError u eta x y →
      RelativeError (u+8*eta) x y := by
    intro x y hx h
    have h' := mixed_relative_of_separated small.unit_nonneg small.floor_nonneg
      (by norm_num : (0 : ℝ) < 1/8) hx h
    convert h' using 1 <;> ring
  exact ⟨fun _ _ hg => convertError hg.2.1 (he.add _ _ hg.1),
    fun _ _ hg => convertError hg.2.1 (he.mul _ _ hg.1)⟩

theorem separated_box {F : Type*} {decode : F → Option ℝ} {g : ScalarGuards}
    {sqrt : Unary decode} {div : Binary decode} (box : GuardBox g sqrt div) :
    GuardBox (separatedGuards g) sqrt div := by
  refine ⟨?_,?_,box.root,box.divide⟩
  · intro x y hx hy
    refine ⟨box.mul x y hx hy,?_,?_⟩
    have hp := (product_interval hx hy).1
    rw [abs_of_nonneg (by linarith)]
    linarith
    have hp := product_interval hx hy
    rw [abs_of_nonneg (by linarith [hp.1])]
    linarith [hp.2]
  · intro s p hs hp
    refine ⟨box.add s p hs hp,?_,?_⟩
    rw [abs_of_nonneg (by linarith [hs.1,hp.1])]
    linarith [hs.1,hp.1]
    rw [abs_of_nonneg (by linarith [hs.1,hp.1])]
    linarith [hs.2,hp.2]

theorem restricted_mixed {model : ScalarModel} {g : ScalarGuards} {u eta : ℝ}
    (he : MixedContracts model g u eta u eta) :
    MixedContracts model (separatedGuards g) u eta u eta :=
  ⟨fun _ _ hg => he.add _ _ hg.1,fun _ _ hg => he.mul _ _ hg.1⟩

theorem pipeline_domain {F : Type*} {decode : F → Option ℝ} {model : ScalarModel}
    {g : ScalarGuards} {sqrt : Unary decode} {div : Binary decode}
    {u eta minimum threshold : ℝ} (small : Small u eta) (box : GuardBox g sqrt div)
    (he : MixedContracts model g u eta u eta)
    (heRoot : MixedProfile Real.sqrt sqrt.model sqrt.guard (fun _ => u) (fun _ => eta))
    (heDiv : MixedProfile Spec.div div.model div.guard (fun _ => u) (fun _ => eta))
    (hm : minimum ≤ 1/8) (ht : 64 < threshold)
    {n : ℕ} (hn : n ≤ 4) (x : Fin (n+1) → ℝ) (hx : ∀ i, 1 ≤ x i ∧ x i ≤ 2) :
    let s := sequentialDot 0 model.add model.mul (n+1) x x
    let r := sqrt.model s
    DotGuards model (separatedGuards g) (n+1) x x ∧
      (1/2 ≤ s ∧ s ≤ 29) ∧ sqrt.guard s ∧ (1/2 ≤ r ∧ r ≤ 7) ∧
      RoundingInput minimum threshold (Real.sqrt s) ∧
      ∀ i, div.guard (x i,r) ∧ RoundingInput minimum threshold (x i/r) ∧
        1/10 ≤ div.model (x i,r) ∧ div.model (x i,r) ≤ 5 := by
  dsimp only
  obtain ⟨hg,lo,hi⟩ := dot_domain small (separated_box box) (restricted_mixed he) hn x hx
  have groot := box.root _ ⟨lo,by linarith⟩
  obtain ⟨exactRoot,rlo,rhi⟩ := root_bounds small heRoot groot ⟨lo,by linarith⟩
  refine ⟨hg,⟨lo,hi⟩,groot,⟨rlo,rhi⟩,
    normal_input hm ht ⟨by linarith [exactRoot.1],by linarith [exactRoot.2]⟩,?_⟩
  intro i
  have gd := box.divide _ _ (hx i) ⟨rlo,rhi⟩
  have qi := quotient_interval (hx i) ⟨rlo,rhi⟩
  have pos : 0 ≤ x i / sqrt.model (sequentialDot 0 model.add model.mul (n+1) x x) := by
    linarith [qi.1]
  have hb := local_cap small (show |x i / sqrt.model (sequentialDot 0 model.add model.mul (n+1) x x)| ≤ 4 by
      rw [abs_of_nonneg pos]; exact qi.2) (heDiv.bound _ gd)
  have hab := abs_le.mp hb
  exact ⟨gd,normal_input hm ht ⟨by linarith [qi.1],by linarith [qi.2]⟩,
    by linarith [qi.1],by linarith [qi.2]⟩

end NumericalAdapters.VectorDomain
