import NumericalAdapters.RangeBase
import Mathlib.Tactic

/-! Directed endpoints. Compute exact rational corner bounds, then ask
the supplier for an outward rounding. An unavailable endpoint stops the
certificate. This certifies containment of a real expression. -/
namespace NumericalAdapters.Enclosure
open FP.Range

structure Supplier where
  down : ℚ → Option ℚ
  up : ℚ → Option ℚ
  lower : ∀ x y, down x = some y → y ≤ x
  upper : ∀ x y, up x = some y → x ≤ y

variable (p : Supplier)

def outward (A : Interval) : Option Interval := do
  let l ← p.down A.lo
  let h ← p.up A.hi
  return ⟨l,h⟩

def add (A B : Interval) := outward p (A.add B)
def mul (A B : Interval) := outward p (A.mul B)

/-- Either sign is allowed, but the full denominator interval must
exclude zero. The reciprocal endpoints are reversed in both cases. -/
def div (A B : Interval) : Option Interval :=
  if 0 < B.lo ∨ B.hi < 0 then mul p A ⟨1/B.hi,1/B.lo⟩ else none

variable {A B J : Interval} {x y : ℝ}

theorem sound (hx : A.Contains x) (h : outward p A = some J) : J.Contains x := by
  cases hl : p.down A.lo with
  | none => simp [outward,hl] at h
  | some l =>
    cases hu : p.up A.hi with
    | none => simp [outward,hl,hu] at h
    | some u =>
      simp [outward,hl,hu] at h
      subst J
      exact ⟨(Rat.cast_le.mpr (p.lower _ _ hl)).trans hx.1,
        hx.2.trans (Rat.cast_le.mpr (p.upper _ _ hu))⟩

theorem add_sound (hx : A.Contains x) (hy : B.Contains y)
    (h : add p A B = some J) : J.Contains (x+y) :=
  sound p (Interval.contains_add hx hy) h

theorem mul_sound (hx : A.Contains x) (hy : B.Contains y)
    (h : mul p A B = some J) : J.Contains (x*y) :=
  sound p (Interval.contains_mul hx hy) h

theorem div_sound (hx : A.Contains x) (hy : B.Contains y)
    (h : div p A B = some J) : y ≠ 0 ∧ J.Contains (x/y) := by
  unfold div at h
  split at h
  next hg =>
    have hb : y ≠ 0 ∧ (1 : ℝ)/B.hi ≤ 1/y ∧ 1/y ≤ 1/B.lo := by
      rcases hg with hp | hn
      · have hl : 0 < (B.lo : ℝ) := by exact_mod_cast hp
        have hpos := hl.trans_le hy.1
        exact ⟨hpos.ne',one_div_le_one_div_of_le hpos hy.2,one_div_le_one_div_of_le hl hy.1⟩
      · have hu : (B.hi : ℝ) < 0 := by exact_mod_cast hn
        have hn' := hy.2.trans_lt hu
        exact ⟨hn'.ne,one_div_le_one_div_of_neg_of_le hu hy.2,
          one_div_le_one_div_of_neg_of_le hn' hy.1⟩
    have hi : Interval.Contains ⟨1/B.hi,1/B.lo⟩ (1/y) := by
      simpa only [Interval.Contains, Rat.cast_div, Rat.cast_one] using hb.2
    exact ⟨hb.1, by simpa [div_eq_mul_inv] using mul_sound p hx hi h⟩
  next => contradiction

def expression (A B C D : Interval) : Option Interval := do
  let t ← mul p A B
  let s ← add p t C
  div p s D

theorem composed {C D : Interval} {z w : ℝ}
    (hx : A.Contains x) (hy : B.Contains y) (hz : C.Contains z) (hw : D.Contains w)
    (h : expression p A B C D = some J) : w ≠ 0 ∧ J.Contains ((x*y+z)/w) := by
  cases ht : mul p A B with
  | none => simp [expression,ht] at h
  | some t =>
    cases hs : add p t C with
    | none => simp [expression,ht,hs] at h
    | some s =>
      exact div_sound p (add_sound p (mul_sound p hx hy ht) hz hs) hw
        (by simpa [expression,ht,hs] using h)

end NumericalAdapters.Enclosure
