import NumericalAdapters.RangeBase
import NumericalAdapters.Profiles
import NumericalAdapters.Schedule
import Mathlib.Analysis.Real.Sqrt

namespace FP.Range
/-- Shared sufficient upper-range check. The supplied rounding law may have
different modes/budgets; its guard must cover this strict input domain. -/
theorem checkRound_of_bound {p : Params} {I J : Interval} {x y : ℝ}
    (hu : 0 ≤ p.u)
    (he : |y - x| ≤ (p.u : ℝ) * |x| + (p.ε : ℝ)) (hx : I.Contains x)
    (hc : checkRound p I = some J) :
    |x| < (p.threshold : ℝ) ∧ J.Contains y := by
  unfold checkRound at hc
  split_ifs at hc with hh
  have hJ : I.inflate (p.u * I.radius + p.ε) = J := Option.some.inj hc
  subst J
  have hr : (I.radius : ℝ) < (p.threshold : ℝ) := by exact_mod_cast hh.2
  have hg := (Interval.abs_le_radius hx).trans_lt hr
  refine ⟨hg, Interval.contains_inflate hx ?_⟩
  have hu' : (0 : ℝ) ≤ (p.u : ℝ) := by exact_mod_cast hu
  have hm := mul_le_mul_of_nonneg_left (Interval.abs_le_radius hx) hu'
  simp only [Rat.cast_add, Rat.cast_mul]
  linarith


theorem checkRound_of_error {p : Params} {round : ℝ → ℝ}
    (hu : 0 ≤ p.u)
    (he : ∀ x, |x| < (p.threshold : ℝ) →
      |round x - x| ≤ (p.u : ℝ) * |x| + (p.ε : ℝ))
    {I J : Interval} {x : ℝ} (hx : I.Contains x)
    (hc : checkRound p I = some J) :
    |x| < (p.threshold : ℝ) ∧ J.Contains (round x) := by
  have hg : |x| < (p.threshold : ℝ) := by
    unfold checkRound at hc
    split_ifs at hc with hh
    exact (Interval.abs_le_radius hx).trans_lt (by exact_mod_cast hh.2)
  exact checkRound_of_bound hu (he x hg) hx hc

namespace Interval
def neg (I : Interval) : Interval := ⟨-I.hi, -I.lo⟩
def sub (I J : Interval) : Interval := I.add J.neg
def fma (I J K : Interval) : Interval := (I.mul J).add K
def Separated (I : Interval) (gap : ℚ) : Prop := 0 < gap ∧ (I.hi ≤ -gap ∨ gap ≤ I.lo)
instance (I : Interval) (gap : ℚ) : Decidable (Separated I gap) :=
  inferInstanceAs (Decidable (0 < gap ∧ (I.hi ≤ -gap ∨ gap ≤ I.lo)))
def SqrtEnclosure (I J : Interval) : Prop :=
  0 ≤ I.lo ∧ 0 ≤ J.lo ∧ J.Valid ∧ J.lo ^ 2 ≤ I.lo ∧ I.hi ≤ J.hi ^ 2
instance (I J : Interval) : Decidable (SqrtEnclosure I J) :=
  inferInstanceAs (Decidable (0 ≤ I.lo ∧ 0 ≤ J.lo ∧ J.Valid ∧
    J.lo ^ 2 ≤ I.lo ∧ I.hi ≤ J.hi ^ 2))

theorem contains_neg {I : Interval} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  simp only [Contains, neg, Rat.cast_neg]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
theorem contains_sub {I J : Interval} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x - y) := by
  simpa only [sub, sub_eq_add_neg] using contains_add hx (contains_neg hy)
theorem contains_fma {I J K : Interval} {x y z : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) (hz : K.Contains z) :
    (I.fma J K).Contains (x * y + z) := contains_add (contains_mul hx hy) hz
theorem separated_sound {I : Interval} {gap : ℚ} {x : ℝ}
    (hx : I.Contains x) (hc : I.Separated gap) :
    (0 : ℝ) < (gap : ℝ) ∧ (gap : ℝ) ≤ |x| ∧ x ≠ 0 := by
  have hg : (0 : ℝ) < (gap : ℝ) := by exact_mod_cast hc.1
  have hl : (gap : ℝ) ≤ |x| := by
    rcases hc.2 with hn | hp
    · have hn' : (I.hi : ℝ) ≤ -(gap : ℝ) := by exact_mod_cast hn
      linarith [hx.2, neg_le_abs x]
    · have hp' : (gap : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hp
      exact hp'.trans (hx.1.trans (le_abs_self x))
  exact ⟨hg, hl, abs_pos.mp (hg.trans_le hl)⟩
theorem contains_div {I J : Interval} {gap : ℚ} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) (hc : J.Separated gap) :
    y ≠ 0 ∧ (symmetric (I.radius / gap)).Contains (x / y) := by
  obtain ⟨hg, hl, hn⟩ := separated_sound hy hc
  refine ⟨hn, contains_symmetric ?_⟩
  rw [Rat.cast_div, abs_div]
  exact div_le_div₀ (le_trans (abs_nonneg x) (abs_le_radius hx)) (abs_le_radius hx) hg hl
theorem contains_sqrt {I J : Interval} {x : ℝ} (hx : I.Contains x)
    (hc : I.SqrtEnclosure J) : 0 ≤ x ∧ J.Contains (Real.sqrt x) := by
  have hl : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hc.1
  have hrl : (0 : ℝ) ≤ (J.lo : ℝ) := by exact_mod_cast hc.2.1
  have hrh : (0 : ℝ) ≤ (J.hi : ℝ) := by
    exact hrl.trans (by exact_mod_cast hc.2.2.1)
  have hslo : (J.lo : ℝ) ^ 2 ≤ (I.lo : ℝ) := by exact_mod_cast hc.2.2.2.1
  have hshi : (I.hi : ℝ) ≤ (J.hi : ℝ) ^ 2 := by exact_mod_cast hc.2.2.2.2
  have hn := hl.trans hx.1
  exact ⟨hn, (Real.le_sqrt hrl hn).mpr (hslo.trans hx.1),
    Real.sqrt_le_iff.mpr ⟨hrh, hx.2.trans hshi⟩⟩
end Interval
end FP.Range

namespace NumericalAdapters.Range
open FP.Range
/-- Both sides of this rounding site are retained. A later site uses stored. -/
structure Site where
  exact : Interval
  stored : Interval
  deriving Repr, DecidableEq
def checkSite (p : Params) (I : Interval) : Option Site :=
  (checkRound p I).map (fun J => ⟨I, J⟩)
def checkAdd (p : Params) (I J : Interval) : Option Site := checkSite p (I.add J)
def checkSub (p : Params) (I J : Interval) : Option Site := checkSite p (I.sub J)
def checkMul (p : Params) (I J : Interval) : Option Site := checkSite p (I.mul J)
def checkFMA (p : Params) (I J K : Interval) : Option Site := checkSite p (I.fma J K)
/-- Casts are independent rounding sites with destination parameters. -/
def checkCast (destination : Params) (I : Interval) : Option Site := checkSite destination I
def checkDiv (p : Params) (I J : Interval) (gap : ℚ) : Option Site :=
  if J.Separated gap then checkSite p (Interval.symmetric (I.radius / gap)) else none
/-- Rational root bounds are supplied and checked; no floating sqrt is used. -/
def checkSqrt (p : Params) (I roots : Interval) : Option Site :=
  if I.SqrtEnclosure roots then checkSite p roots else none

theorem checkSite_of_bound {p : Params} {I : Interval} {c : Site} {x y : ℝ}
    (hu : 0 ≤ p.u)
    (he : |y - x| ≤ (p.u : ℝ) * |x| + (p.ε : ℝ)) (hx : I.Contains x)
    (hc : checkSite p I = some c) :
    c.exact.Contains x ∧ |x| < (p.threshold : ℝ) ∧ c.stored.Contains (y) := by
  unfold checkSite at hc
  cases hr : checkRound p I with
  | none => simp [hr] at hc
  | some J =>
    have hd : (⟨I, J⟩ : Site) = c := by simpa [hr] using hc
    subst c
    obtain ⟨hg, hv⟩ := checkRound_of_bound hu he hx hr
    exact ⟨hx, hg, hv⟩


theorem checkSite_sound {p : Params} {round : ℝ → ℝ} (hu : 0 ≤ p.u)
    (he : ∀ x, |x| < (p.threshold : ℝ) →
      |round x - x| ≤ (p.u : ℝ) * |x| + (p.ε : ℝ))
    {I : Interval} {c : Site} {x : ℝ} (hx : I.Contains x)
    (hc : checkSite p I = some c) :
    c.exact.Contains x ∧ |x| < (p.threshold : ℝ) ∧ c.stored.Contains (round x) := by
  unfold checkSite at hc
  cases hr : checkRound p I with
  | none => simp [hr] at hc
  | some J =>
      have hd : (⟨I, J⟩ : Site) = c := by simpa [hr] using hc
      subst c
      obtain ⟨hg, hv⟩ := checkRound_of_error hu he hx hr
      exact ⟨hx, hg, hv⟩

theorem checkDiv_sound {p : Params} {round : ℝ → ℝ} (hu : 0 ≤ p.u)
    (he : ∀ x, |x| < (p.threshold : ℝ) →
      |round x - x| ≤ (p.u : ℝ) * |x| + (p.ε : ℝ))
    {I J : Interval} {gap : ℚ} {c : Site} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) (hc : checkDiv p I J gap = some c) :
    y ≠ 0 ∧ c.exact.Contains (x / y) ∧ |x / y| < (p.threshold : ℝ) ∧
      c.stored.Contains (round (x / y)) := by
  unfold checkDiv at hc
  split_ifs at hc with hs
  obtain ⟨hn, hq⟩ := Interval.contains_div hx hy hs
  exact ⟨hn, checkSite_sound hu he hq hc⟩

theorem checkSqrt_sound {p : Params} {round : ℝ → ℝ} (hu : 0 ≤ p.u)
    (he : ∀ x, |x| < (p.threshold : ℝ) →
      |round x - x| ≤ (p.u : ℝ) * |x| + (p.ε : ℝ))
    {I roots : Interval} {c : Site} {x : ℝ}
    (hx : I.Contains x) (hc : checkSqrt p I roots = some c) :
    0 ≤ x ∧ c.exact.Contains (Real.sqrt x) ∧
      |Real.sqrt x| < (p.threshold : ℝ) ∧ c.stored.Contains (round (Real.sqrt x)) := by
  unfold checkSqrt at hc
  split_ifs at hc with hs
  obtain ⟨hn, hr⟩ := Interval.contains_sqrt hx hs
  exact ⟨hn, checkSite_sound hu he hr hc⟩

theorem checkSite_of_profile {p : Params} {round : ℝ → ℝ} {guard : ℝ → Prop}
    (hu : 0 ≤ p.u)
    (he : NumericalAdapters.Profiles.MixedProfile id round guard (fun _ => (p.u : ℝ)) (fun _ => (p.ε : ℝ)))
    (cover : ∀ x, |x| < (p.threshold : ℝ) → guard x)
    {I : Interval} {c : Site} {x : ℝ} (hx : I.Contains x) (hc : checkSite p I = some c) :
    c.exact.Contains x ∧ |x| < (p.threshold : ℝ) ∧ c.stored.Contains (round x) :=
  checkSite_sound hu (fun x hg => he.bound x (cover x hg)) hx hc

theorem checked_execution {α : Type*} {p : Params} {round : ℝ → ℝ}
    {run : ℝ → α} {decode : α → Option ℝ}
    (hu : 0 ≤ p.u)
    (he : ∀ x, |x| < (p.threshold : ℝ) →
      |round x - x| ≤ (p.u : ℝ) * |x| + (p.ε : ℝ))
    (hr : OperationRealizesOn run decode round (fun x => |x| < (p.threshold : ℝ)))
    {I : Interval} {c : Site} {x : ℝ} (hx : I.Contains x) (hc : checkSite p I = some c) :
    c.exact.Contains x ∧ ∃ y, decode (run x) = some y ∧ c.stored.Contains y := by
  obtain ⟨hi, hg, hv⟩ := checkSite_sound hu he hx hc
  exact ⟨hi, round x, hr.value x hg, hv⟩

/-- The checker composes supplied site certificates; its soundness refers to
the existing ordered list fold, not a reassociated real sum. -/
def checkFold {C β : Type*} (check : C → β → Option C) (initial : C) : List β → Option C
  | [] => some initial
  | b :: bs => do
    let next ← check initial b
    checkFold check next bs

theorem checkFold_sound {C σ β : Type*} {contains : C → σ → Prop}
    {check : C → β → Option C} {step : σ → β → σ}
    {guard : σ → β → Prop} {input : β → Prop}
    (hs : ∀ c s b d, contains c s → input b → check c b = some d →
      guard s b ∧ contains d (step s b))
    {bs : List β} (hb : ∀ b ∈ bs, input b) {c d : C} {s : σ}
    (hi : contains c s) (hc : checkFold check c bs = some d) :
    FoldGuards step guard s bs ∧ contains d (bs.foldl step s) := by
  induction bs generalizing c s with
  | nil =>
      have hd : c = d := Option.some.inj hc
      subst d
      exact ⟨trivial, hi⟩
  | cons b bs ih =>
      cases hn : check c b with
      | none => simp [checkFold, hn] at hc
      | some next =>
          have ht : checkFold check next bs = some d := by simpa [checkFold, hn] using hc
          obtain ⟨hg, hp⟩ := hs c s b next hi (hb b (by simp)) hn
          obtain ⟨hgs, hout⟩ := ih (fun a ha => hb a (by simp [ha])) hp ht
          exact ⟨⟨hg, hgs⟩, hout⟩

/-- Finite index loops use the same finRange order as Fin.foldl. -/
theorem checkFinFold_sound {C σ : Type*} {n : ℕ} {contains : C → σ → Prop}
    {check : C → Fin n → Option C} {step : σ → Fin n → σ} {guard : σ → Fin n → Prop}
    (hs : ∀ c s i d, contains c s → check c i = some d →
      guard s i ∧ contains d (step s i))
    {c d : C} {s : σ} (hi : contains c s)
    (hc : checkFold check c (List.finRange n) = some d) :
    FoldGuards step guard s (List.finRange n) ∧ contains d (Fin.foldl n step s) := by
  rw [Fin.foldl_eq_foldl_finRange]
  exact checkFold_sound (input := fun _ => True)
    (fun c s i d hi _ hc => hs c s i d hi hc) (fun _ _ => trivial) hi hc

def checkSumStep {ι : Type*} (p : ι → Params) (bounds : ι → Interval)
    (I : Interval) (i : ι) : Option Interval := (checkAdd (p i) I (bounds i)).map Site.stored

theorem checkSumStep_sound {ι : Type*} {p : ι → Params} {bounds : ι → Interval}
    {round : ι → ℝ → ℝ} {terms : ι → ℝ}
    (hu : ∀ i, 0 ≤ (p i).u)
    (he : ∀ i x, |x| < ((p i).threshold : ℝ) →
      |round i x - x| ≤ ((p i).u : ℝ) * |x| + ((p i).ε : ℝ))
    (ht : ∀ i, (bounds i).Contains (terms i))
    {I J : Interval} {s : ℝ} (hi : I.Contains s) (i : ι)
    (hc : checkSumStep p bounds I i = some J) :
    |s + terms i| < ((p i).threshold : ℝ) ∧ J.Contains (round i (s + terms i)) := by
  unfold checkSumStep at hc
  cases hs : checkAdd (p i) I (bounds i) with
  | none => simp [hs] at hc
  | some c =>
      have hj : c.stored = J := by simpa [hs] using hc
      subst J
      exact (checkSite_sound (hu i) (he i) (Interval.contains_add hi (ht i)) hs).2

theorem checkSumFold_sound {n : ℕ} {p : Fin n → Params} {bounds : Fin n → Interval}
    {round : Fin n → ℝ → ℝ} {terms : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ (p i).u)
    (he : ∀ i x, |x| < ((p i).threshold : ℝ) →
      |round i x - x| ≤ ((p i).u : ℝ) * |x| + ((p i).ε : ℝ))
    (ht : ∀ i, (bounds i).Contains (terms i))
    {I J : Interval} {s : ℝ} (hi : I.Contains s)
    (hc : checkFold (checkSumStep p bounds) I (List.finRange n) = some J) :
    FoldGuards (fun s i => round i (s + terms i))
      (fun s i => |s + terms i| < ((p i).threshold : ℝ)) s (List.finRange n) ∧
    J.Contains (Fin.foldl n (fun s i => round i (s + terms i)) s) :=
  checkFinFold_sound (contains := Interval.Contains) (fun _ _ i _ hi hc => checkSumStep_sound hu he ht hi i hc) hi hc

theorem checked_vector {ι : Type*} {p : ι → Params} {round : ι → ℝ → ℝ}
    (hu : ∀ i, 0 ≤ (p i).u)
    (he : ∀ i x, |x| < ((p i).threshold : ℝ) →
      |round i x - x| ≤ ((p i).u : ℝ) * |x| + ((p i).ε : ℝ))
    {I : ι → Interval} {c : ι → Site} {x : ι → ℝ}
    (hx : ∀ i, (I i).Contains (x i))
    (hc : ∀ i, checkSite (p i) (I i) = some (c i)) :
    ∀ i, (c i).exact.Contains (x i) ∧ |x i| < ((p i).threshold : ℝ) ∧
      (c i).stored.Contains (round i (x i)) :=
  fun i => checkSite_sound (hu i) (he i) (hx i) (hc i)

theorem checked_matrix {ι κ : Type*} {p : ι → κ → Params} {round : ι → κ → ℝ → ℝ}
    (hu : ∀ i j, 0 ≤ (p i j).u)
    (he : ∀ i j x, |x| < ((p i j).threshold : ℝ) →
      |round i j x - x| ≤ ((p i j).u : ℝ) * |x| + ((p i j).ε : ℝ))
    {I : ι → κ → Interval} {c : ι → κ → Site} {x : ι → κ → ℝ}
    (hx : ∀ i j, (I i j).Contains (x i j))
    (hc : ∀ i j, checkSite (p i j) (I i j) = some (c i j)) :
    ∀ i j, (c i j).exact.Contains (x i j) ∧ |x i j| < ((p i j).threshold : ℝ) ∧
      (c i j).stored.Contains (round i j (x i j)) :=
  fun i j => checkSite_sound (hu i j) (he i j) (hx i j) (hc i j)

end NumericalAdapters.Range
