import NumericalAdapters.Operation
import Mathlib.Tactic

/-! Nearest-even and three directed rounding modes, with explicit half-quantum and one-quantum
budgets. Nearest-away has no constructor in this four-mode interface. -/
noncomputable section
namespace NumericalAdapters
universe u

inductive FourMode where
  | nearestEven | towardZero | towardPositive | towardNegative
  deriving DecidableEq

def FourMode.multiplier : FourMode → ℝ
  | .nearestEven => 1
  | _ => 2

def FourMode.quantumFraction : FourMode → ℝ
  | .nearestEven => 1 / 2
  | _ => 1

/-- Error estimates are local to the exact rounding input and quantum.
Providers prove the quantum envelope on a guard. No lower-range assumption is
implicit, and an additive term cannot be dropped by changing the mode. -/
structure ModeQuantumOn {ι : Type u} (exact : ι → ℝ)
    (round : FourMode → ι → ℝ) (guard : ι → Prop)
    (quantum : ι → ℝ) (u eta : ℝ) : Prop where
  halfEnvelope : ∀ i, guard i → quantum i / 2 ≤ u * |exact i| + eta
  nearest : ∀ i, guard i → |round .nearestEven i - exact i| ≤ quantum i / 2
  directed : ∀ mode, mode ≠ .nearestEven → ∀ i, guard i →
    |round mode i - exact i| < quantum i

namespace ModeQuantumOn
variable {ι : Type u} {exact : ι → ℝ} {round : FourMode → ι → ℝ}
  {guard : ι → Prop} {quantum : ι → ℝ} {u eta : ℝ}

theorem mixed_bound (h : ModeQuantumOn exact round guard quantum u eta)
    (mode : FourMode) {i : ι} (hg : guard i) :
    |round mode i - exact i| ≤ (mode.multiplier * u) * |exact i| +
      mode.multiplier * eta := by
  have he := h.halfEnvelope i hg
  cases mode with
  | nearestEven => simpa [FourMode.multiplier] using (h.nearest i hg).trans he
  | towardZero =>
    have hd := h.directed .towardZero (by decide) i hg
    simp only [FourMode.multiplier]
    nlinarith
  | towardPositive =>
    have hd := h.directed .towardPositive (by decide) i hg
    simp only [FourMode.multiplier]
    nlinarith
  | towardNegative =>
    have hd := h.directed .towardNegative (by decide) i hg
    simp only [FourMode.multiplier]
    nlinarith

theorem directed_lt (h : ModeQuantumOn exact round guard quantum u eta)
    {mode : FourMode} (hm : mode ≠ .nearestEven) {i : ι} (hg : guard i) :
    |round mode i - exact i| < (2 * u) * |exact i| + 2 * eta := by
  have he := h.halfEnvelope i hg
  have hd := h.directed mode hm i hg
  nlinarith

theorem contract (h : ModeQuantumOn exact round guard quantum u eta) (mode : FourMode) :
    OperationErrorOn exact (round mode) guard
      (fun _ x y => |y - x| ≤ (mode.multiplier * u) * |x| + mode.multiplier * eta) :=
  ⟨fun _ hg => h.mixed_bound mode hg⟩

/-- The pure-relative profile requires an envelope with eta=0 at the visited site. -/
theorem relative_bound (h : ModeQuantumOn exact round guard quantum u 0)
    (mode : FourMode) {i : ι} (hg : guard i) :
    |round mode i - exact i| ≤ (mode.multiplier * u) * |exact i| := by
  simpa using h.mixed_bound mode hg

theorem execution (h : ModeQuantumOn exact round guard quantum u eta)
    {α : Type*} {execute : FourMode → ι → α} {decode : α → Option ℝ}
    (mode : FourMode) (hr : OperationRealizesOn (execute mode) decode (round mode) guard)
    {i : ι} (hg : guard i) :
    ∃ y, decode (execute mode i) = some y ∧
      |y - exact i| ≤ (mode.multiplier * u) * |exact i| + mode.multiplier * eta :=
  hr.transfer (h.contract mode) i hg

end ModeQuantumOn
end NumericalAdapters
