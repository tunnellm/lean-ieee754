import NumericalAdapters.Schedule
import NumericalAdapters.Error.Mixed
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.Normed.Group.Basic

/-! Local residuals and algorithm-supplied gains for a finite rounded trajectory.
Mathlib supplies the product-form discrete Grönwall theorem. The adapter below
requires premises only before the specified endpoint, including all local floors.
No nonexpansiveness or conditioning property follows from a rounding contract. -/
noncomputable section
namespace NumericalAdapters.StateError
open scoped BigOperators

private theorem product_cap {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  first
  | exact Finset.prod_le_one₀ h0 h1
  | exact Finset.prod_le_one h0 h1

theorem product_sum_bound (error gain residual : ℕ → ℝ) (initial : ℝ) (n : ℕ)
    (hi : error 0 ≤ initial) (hg : ∀ k, k < n → 0 ≤ gain k)
    (hs : ∀ k, k < n → error (k+1) ≤ gain k*error k+residual k) :
    error n ≤ initial*(∏ k ∈ Finset.range n, gain k) +
      ∑ k ∈ Finset.range n, residual k*(∏ j ∈ Finset.Ico (k+1) n, gain j) := by
  let E := fun k => if k ≤ n then error k else 0
  let G := fun k => if k < n then gain k else 0
  let R := fun k => if k < n then residual k else 0
  have globalStep : ∀ k ≥ 0, E (k+1) ≤ G k*E k+R k := by
    intro k _
    by_cases hk : k < n
    · simpa [E,G,R,hk,show k ≤ n by omega,show k+1 ≤ n by omega] using hs k hk
    · simp [E,G,R,hk,show ¬k+1 ≤ n by omega]
  have globalGain : ∀ k ≥ 0, 0 ≤ G k := by
    intro k _
    by_cases hk : k < n
    · simpa [G,hk] using hg k hk
    · simp [G,hk]
  have bound := discrete_gronwall_prod_general globalStep globalGain (show 0 ≤ n by omega)
  have prod : ∀ lo, (∏ k ∈ Finset.Ico lo n, G k) = ∏ k ∈ Finset.Ico lo n, gain k := by
    intro lo
    apply Finset.prod_congr rfl
    intro k hk
    simp [G,(Finset.mem_Ico.mp hk).2]
  have sum : (∑ k ∈ Finset.range n, R k*(∏ j ∈ Finset.Ico (k+1) n, gain j)) =
      ∑ k ∈ Finset.range n, residual k*(∏ j ∈ Finset.Ico (k+1) n, gain j) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [R,Finset.mem_range.mp hk]
  have rangeProd : (∏ k ∈ Finset.range n, G k) = ∏ k ∈ Finset.range n, gain k := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [G,Finset.mem_range.mp hk]
  simp only [E,le_refl,Nat.zero_le,ite_true,prod,Nat.Ico_zero_eq_range,rangeProd,sum] at bound
  have nonneg : 0 ≤ ∏ k ∈ Finset.range n, gain k :=
    Finset.prod_nonneg (fun k hk => hg k (Finset.mem_range.mp hk))
  exact bound.trans (add_le_add (mul_le_mul_of_nonneg_right hi nonneg) le_rfl)

theorem nonexpansive_bound (error gain residual : ℕ → ℝ) (initial : ℝ) (n : ℕ)
    (hinitial : 0 ≤ initial) (hi : error 0 ≤ initial)
    (hg : ∀ k, k < n → 0 ≤ gain k ∧ gain k ≤ 1)
    (hr : ∀ k, k < n → 0 ≤ residual k)
    (hs : ∀ k, k < n → error (k+1) ≤ gain k*error k+residual k) :
    error n ≤ initial + ∑ k ∈ Finset.range n, residual k := by
  have bound := product_sum_bound error gain residual initial n hi (fun k hk => (hg k hk).1) hs
  have hp : (∏ k ∈ Finset.range n, gain k) ≤ 1 :=
    product_cap (fun k hk => (hg k (Finset.mem_range.mp hk)).1)
      (fun k hk => (hg k (Finset.mem_range.mp hk)).2)
  have first : initial*(∏ k ∈ Finset.range n, gain k) ≤ initial := by
    simpa using mul_le_mul_of_nonneg_left hp hinitial
  have rest : (∑ k ∈ Finset.range n, residual k*(∏ j ∈ Finset.Ico (k+1) n, gain j)) ≤
      ∑ k ∈ Finset.range n, residual k := by
    apply Finset.sum_le_sum
    intro k hk
    have tail : (∏ j ∈ Finset.Ico (k+1) n, gain j) ≤ 1 :=
      product_cap (fun j hj => (hg j (Finset.mem_Ico.mp hj).2).1)
        (fun j hj => (hg j (Finset.mem_Ico.mp hj).2).2)
    simpa using mul_le_mul_of_nonneg_left tail (hr k (Finset.mem_range.mp hk))
  exact bound.trans (add_le_add first rest)

theorem local_step {V : Type*} [SeminormedAddCommGroup V]
    (exactStep : V → V) (computed ideal next : V) {gain residual : ℝ}
    (hr : ‖next-exactStep computed‖ ≤ residual)
    (hl : ‖exactStep computed-exactStep ideal‖ ≤ gain*‖computed-ideal‖) :
    ‖next-exactStep ideal‖ ≤ gain*‖computed-ideal‖+residual := by
  have identity : next-exactStep ideal =
      (next-exactStep computed)+(exactStep computed-exactStep ideal) := by abel
  rw [identity]
  exact (norm_add_le _ _).trans ((add_le_add hr hl).trans_eq (add_comm _ _))

theorem recurrence_bound {V : Type*} [SeminormedAddCommGroup V]
    (exactStep roundedStep : ℕ → V → V) (exactInitial roundedInitial : V)
    (gain residual : ℕ → ℝ) (initial : ℝ) (n : ℕ)
    (hi : ‖roundedInitial-exactInitial‖ ≤ initial)
    (hg : ∀ k, k < n → 0 ≤ gain k)
    (hr : ∀ k, k < n →
      ‖roundedStep k (Schedule.recurrence roundedStep roundedInitial k) -
        exactStep k (Schedule.recurrence roundedStep roundedInitial k)‖ ≤ residual k)
    (hl : ∀ k, k < n →
      ‖exactStep k (Schedule.recurrence roundedStep roundedInitial k) -
        exactStep k (Schedule.recurrence exactStep exactInitial k)‖ ≤
          gain k*‖Schedule.recurrence roundedStep roundedInitial k -
            Schedule.recurrence exactStep exactInitial k‖) :
    ‖Schedule.recurrence roundedStep roundedInitial n-Schedule.recurrence exactStep exactInitial n‖ ≤
      initial*(∏ k ∈ Finset.range n, gain k) +
        ∑ k ∈ Finset.range n, residual k*(∏ j ∈ Finset.Ico (k+1) n, gain j) := by
  apply product_sum_bound _ gain residual initial n hi hg
  intro k hk
  exact local_step (exactStep k) _ _ _ (hr k hk) (hl k hk)

end NumericalAdapters.StateError
