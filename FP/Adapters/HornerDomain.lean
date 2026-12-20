import FP.Adapters.Horner

/-! One bounded demonstration domain: leading coefficient and remaining
coefficients in [1,2], argument zero or in [1/2,1], and at most five Horner steps.
The common invariant is supplied to each backend's operation guards. -/
namespace FP.Adapters.HornerDomain
open NumericalAdapters

def Argument (x : ℝ) : Prop := x = 0 ∨ 1 / 2 ≤ x ∧ x ≤ 1
def Coefficient (c : ℝ) : Prop := 1 ≤ c ∧ c ≤ 2
def Invariant (k : ℕ) (s : ℝ) : Prop := 1 / 2 ≤ s ∧ s ≤ 2 + 3 * (k : ℝ)

structure GuardBox (g : ScalarGuards) : Prop where
  mul : ∀ s x : ℝ, 1 / 2 ≤ s → s ≤ 17 → Argument x → g.mul s x
  add : ∀ p c : ℝ, 0 ≤ p → p ≤ 18 → Coefficient c → g.add p c

theorem step {m : ScalarModel} {g : ScalarGuards} {u x s c : ℝ} {k : ℕ}
    (_hu : 0 ≤ u) (hcap : u ≤ 1 / 1000) (h : RelativeContracts m g u u)
    (hg : GuardBox g) (hx : Argument x) (hc : Coefficient c)
    (hk : k < 5) (hs : Invariant k s) :
    (g.mul s x ∧ g.add (m.mul s x) c) ∧ Invariant (k + 1) (m.mulAdd s x c) := by
  have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have hs14 : s ≤ 14 := by linarith [hs.2]
  have hx0 : 0 ≤ x := by rcases hx with rfl | hx; norm_num; linarith [hx.1]
  have hx1 : x ≤ 1 := by rcases hx with rfl | hx; norm_num; exact hx.2
  have hprod0 : 0 ≤ s * x := mul_nonneg hs0 hx0
  have hprod : s * x ≤ s := by nlinarith
  have hm := hg.mul s x hs.1 (by linarith) hx
  have hp := h.mul s x hm
  have hpabs := relative_abs_bound hp
  rw [abs_of_nonneg hprod0] at hpabs
  have hpbudget : u * (s * x) ≤ 1 / 8 := by
    calc
      _ ≤ (1 / 1000 : ℝ) * (s * x) := mul_le_mul_of_nonneg_right hcap hprod0
      _ ≤ (1 / 1000 : ℝ) * s := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ ≤ _ := by linarith
  have hpdiff : |m.mul s x - s * x| ≤ 1 / 8 := hpabs.trans hpbudget
  have hp0 : 0 ≤ m.mul s x := by
    obtain ⟨d, hd, hp⟩ := hp
    have hd' := (abs_le.mp hd).1
    rw [hp]
    exact mul_nonneg hprod0 (by linarith)
  have hpupper : m.mul s x ≤ s + 1 / 8 := by
    have he := (abs_le.mp hpdiff).2
    linarith
  have hp18 : m.mul s x ≤ 18 := by linarith
  have ha := hg.add (m.mul s x) c hp0 hp18 hc
  have haabs := relative_abs_bound (h.add (m.mul s x) c ha)
  have hsum0 : 0 ≤ m.mul s x + c := by linarith [hc.1]
  rw [abs_of_nonneg hsum0] at haabs
  have hasum : m.mul s x + c ≤ 20 := by linarith [hc.2]
  have habudget : u * (m.mul s x + c) ≤ 1 / 4 := by
    calc
      _ ≤ (1 / 1000 : ℝ) * (m.mul s x + c) :=
        mul_le_mul_of_nonneg_right hcap hsum0
      _ ≤ _ := by linarith
  have hadiff := abs_le.mp (haabs.trans habudget)
  refine ⟨⟨hm, ha⟩, ?_⟩
  change 1 / 2 ≤ m.add (m.mul s x) c ∧
    m.add (m.mul s x) c ≤ 2 + 3 * ((k + 1 : ℕ) : ℝ)
  push_cast
  constructor <;> linarith [hc.1, hc.2, hs.2]


theorem trace {m : ScalarModel} {g : ScalarGuards} {u x : ℝ}
    (hu : 0 ≤ u) (hcap : u ≤ 1 / 1000) (h : RelativeContracts m g u u)
    (hg : GuardBox g) (hx : Argument x)
    (n : ℕ) (s : ℝ) (cs : List ℝ) (hcs : ∀ c ∈ cs, Coefficient c)
    (hlen : n + cs.length ≤ 5) (hs : Invariant n s) :
    Horner.sites m g x s cs ∧
      Invariant (n + cs.length) (Horner.rounded m x s cs) := by
  exact foldGuards_of_bounded_invariant
    (P := Invariant) (input := Coefficient) (limit := 5)
    (fun k s c hk hc hs => step hu hcap h hg hx hc hk hs) hcs hlen hs

theorem domain {m : ScalarModel} {g : ScalarGuards} {u x a : ℝ}
    (hu : 0 ≤ u) (hcap : u ≤ 1 / 1000) (h : RelativeContracts m g u u)
    (hg : GuardBox g) (hx : Argument x) (ha : Coefficient a)
    (cs : List ℝ) (hcs : ∀ c ∈ cs, Coefficient c) (hlen : cs.length ≤ 5) :
    Horner.sites m g x a cs ∧
      Invariant cs.length (Horner.rounded m x a cs) := by
  simpa using trace hu hcap h hg hx 0 a cs hcs (by simpa using hlen)
    (by simp only [Invariant, Nat.cast_zero, mul_zero, add_zero]
        constructor <;> linarith [ha.1, ha.2])

end FP.Adapters.HornerDomain
