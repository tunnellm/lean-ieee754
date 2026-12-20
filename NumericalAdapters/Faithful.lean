import NumericalAdapters.ModeSelection
import Mathlib.Tactic.Linarith

/-! One-site accuracy in a discrete representable set. The spacing
belongs to a specific bracket. At an exact input both ends coincide. -/
namespace NumericalAdapters

structure Bracket (rep : ℝ → Prop) (x lo hi : ℝ) : Prop where
  lower : rep lo
  upper : rep hi
  left : lo ≤ x
  right : x ≤ hi
  greatest : ∀ z, rep z → z ≤ x → z ≤ lo
  least : ∀ z, rep z → x ≤ z → hi ≤ z

namespace Bracket
variable {rep : ℝ → Prop} {x lo hi y : ℝ}

def Faithful (lo hi y : ℝ) := y = lo ∨ y = hi

def Adjacent (rep : ℝ → Prop) (lo hi : ℝ) :=
  rep lo ∧ rep hi ∧ lo < hi ∧ ∀ z, rep z → z ≤ lo ∨ hi ≤ z

noncomputable def spacing (lo hi : ℝ) := hi - lo

/-- Nearest with an explicit midpoint choice, expressed by a predicate
on the selected endpoint. The tie rule is relevant only for distinct ends. -/
structure Nearest (rep : ℝ → Prop) (tie : ℝ → Prop) (x lo hi y : ℝ) : Prop where
  stored : rep y
  best : ∀ z, rep z → |y - x| ≤ |z - x|
  midpoint : lo < hi → x - lo = hi - x → tie y

theorem adjacent (b : Bracket rep x lo hi) (hne : lo ≠ hi) : Adjacent rep lo hi := by
  refine ⟨b.lower, b.upper, lt_of_le_of_ne (b.left.trans b.right) hne, ?_⟩
  intro z hz
  exact (le_total z x).imp (b.greatest z hz) (b.least z hz)

theorem faithful (b : Bracket rep x lo hi) (hy : rep y)
    (bounds : lo ≤ y ∧ y ≤ hi) : Faithful lo hi y := by
  rcases le_total y x with h | h
  · exact .inl (le_antisymm (b.greatest y hy h) bounds.1)
  · exact .inr (le_antisymm bounds.2 (b.least y hy h))

theorem nearest (b : Bracket rep x lo hi) {tie : ℝ → Prop}
    (h : Nearest rep tie x lo hi y) : Faithful lo hi y := by
  apply b.faithful h.stored
  have hl := h.best lo b.lower
  have hh := h.best hi b.upper
  rw [abs_of_nonpos (sub_nonpos.mpr b.left)] at hl
  rw [abs_of_nonneg (sub_nonneg.mpr b.right)] at hh
  exact ⟨by linarith [(abs_le.mp hl).1], by linarith [(abs_le.mp hh).2]⟩

theorem ulp (b : Bracket rep x lo hi) (h : Faithful lo hi y) :
    |y - x| ≤ spacing lo hi := by
  unfold spacing
  rcases h with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith [b.left, b.right]

theorem half_ulp (b : Bracket rep x lo hi) {tie : ℝ → Prop}
    (h : Nearest rep tie x lo hi y) : |y - x| ≤ spacing lo hi / 2 := by
  have hl := h.best lo b.lower
  have hh := h.best hi b.upper
  rw [abs_of_nonpos (sub_nonpos.mpr b.left)] at hl
  rw [abs_of_nonneg (sub_nonneg.mpr b.right)] at hh
  unfold spacing
  linarith

end Bracket
end NumericalAdapters
