import FP.Adapters.ModeProfile
import NumericalAdapters.Faithful

namespace FP.Adapters.IEEEFaithful
open FP.IEEE NumericalAdapters ModeProfile

theorem bracket (F : Format) (x : ℝ) (hl : InRange F .towardNegative x)
    (hu : InRange F .towardPositive x) :
    Bracket F.Representable x (round F .towardNegative x) (round F .towardPositive x) :=
  ⟨Spec.roundWithMode_representable _ _ _ hl, Spec.roundWithMode_representable _ _ _ hu,
    Spec.roundWithMode_down _ _, Spec.roundWithMode_up _ _,
    Spec.roundWithMode_le_down F x, Spec.roundWithMode_up_le F x⟩

theorem endpoints (m : Mode) (t : ℝ) :
    Spec.roundInteger (toIEEE m) t = ⌊t⌋ ∨ Spec.roundInteger (toIEEE m) t = ⌈t⌉ := by
  have he := abs_lt.mp (Spec.roundInteger_error_lt_one (toIEEE m) t)
  have hl : ⌊t⌋ ≤ Spec.roundInteger (toIEEE m) t := Int.floor_le_iff.mpr (by linarith)
  have hu : Spec.roundInteger (toIEEE m) t ≤ ⌈t⌉ := by
    by_contra! h
    have hc : (⌈t⌉ : ℝ) + 1 ≤ (Spec.roundInteger (toIEEE m) t : ℝ) := by
      exact_mod_cast (show ⌈t⌉ + 1 ≤ Spec.roundInteger (toIEEE m) t by omega)
    linarith [Int.le_ceil t]
  have := Int.ceil_le_floor_add_one t
  omega

theorem faithful (F : Format) (m : Mode) (x : ℝ) :
    Bracket.Faithful (round F .towardNegative x) (round F .towardPositive x) (round F m x) := by
  unfold Bracket.Faithful ModeProfile.round Spec.roundWithMode
  rcases endpoints m (x / F.quantum x) with h | h
  · left; rw [h]; rfl
  · right; rw [h]; rfl

theorem ulp (F : Format) (m : Mode) (x : ℝ) (hl : InRange F .towardNegative x)
    (hu : InRange F .towardPositive x) :
    |round F m x - x| ≤ Bracket.spacing (round F .towardNegative x) (round F .towardPositive x) :=
  (bracket F x hl hu).ulp (faithful F m x)

/-- Integer parity selects the nearest-even endpoint at a tie.
The scaled integer is the significand on the input's lattice. -/
theorem tie_even (k : ℤ) :
    Spec.roundInteger (toIEEE .nearestEven) ((k : ℝ) + 1/2) = k + k % 2 := by
  have hf : ⌊(k : ℝ) + 1/2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  simp only [toIEEE, Spec.roundInteger, roundEven, hf, add_sub_cancel_left, lt_self_iff_false, if_false]

end FP.Adapters.IEEEFaithful
