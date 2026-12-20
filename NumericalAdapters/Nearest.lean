import NumericalAdapters.Representation
import Mathlib.Tactic

/-! Finite nearest relations and selector transfer. Representability correspondence,
finite execution, tie policy, and guard are separate obligations. Arbitrary nearest
choices need not agree at a tie. No finite selector is identified with overflow. -/
namespace NumericalAdapters
universe u v

def Nearest (S : ℝ → Prop) (x y : ℝ) : Prop :=
  S y ∧ ∀ z, S z → |x - y| ≤ |x - z|

theorem Nearest.congr {S T : ℝ → Prop} (h : ∀ y, S y ↔ T y) {x y : ℝ} :
    Nearest S x y ↔ Nearest T x y := by
  constructor
  · intro hy
    exact ⟨(h y).mp hy.1, fun z hz => hy.2 z ((h z).mpr hz)⟩
  · intro hy
    exact ⟨(h y).mpr hy.1, fun z hz => hy.2 z ((h z).mp hz)⟩

theorem Nearest.restrict {S T : ℝ → Prop} {x y : ℝ}
    (h : Nearest S x y) (hy : T y) (hsub : ∀ z, T z → S z) :
    Nearest T x y := ⟨hy, fun z hz => h.2 z (hsub z hz)⟩

theorem Nearest.eq_self {S : ℝ → Prop} {x y : ℝ}
    (h : Nearest S x y) (hx : S x) : y = x := by
  have hz := h.2 x hx
  have he : x - y = 0 := abs_nonpos_iff.mp (by simpa using hz)
  linarith

/-- Distinct real minimizers can differ only at their midpoint. -/
theorem Nearest.midpoint_of_ne {S : ℝ → Prop} {x a b : ℝ}
    (ha : Nearest S x a) (hb : Nearest S x b) (hne : a ≠ b) :
    x = (a + b) / 2 := by
  have he : |x - a| = |x - b| := le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)
  rcases abs_eq_abs.mp he with hs | hs
  · exact (hne (by linarith)).elim
  · linarith

/-- Excludes midpoint ties only between actual nearest candidates. -/
def NoNearestTie (S : ℝ → Prop) (x : ℝ) : Prop :=
  ∀ a b, Nearest S x a → Nearest S x b → a ≠ b → x ≠ (a + b) / 2

theorem Nearest.unique {S : ℝ → Prop} {x a b : ℝ}
    (ha : Nearest S x a) (hb : Nearest S x b) (ht : NoNearestTie S x) : a = b := by
  by_contra hne
  exact ht a b ha hb hne (ha.midpoint_of_ne hb hne)

theorem noNearestTie_of_mem {S : ℝ → Prop} {x : ℝ} (hx : S x) : NoNearestTie S x := by
  intro a b ha hb hne _
  exact hne ((ha.eq_self hx).trans (hb.eq_self hx).symm)

/-- Source-set correspondence includes all finite values, including zero and
subnormals. The provider must prove it; descriptor equality alone is insufficient. -/
structure FiniteNearestAdapter {α : Type u} {ι : Type v}
    (decode : α → Option ℝ) (exact : ι → ℝ) (run : ι → α)
    (sourceSet : ℝ → Prop) (guard : ι → Prop) : Prop where
  represents : ∀ y, Representable decode y ↔ sourceSet y
  nearest : ∀ i, guard i → ∃ y, decode (run i) = some y ∧
    Nearest (Representable decode) (exact i) y

namespace FiniteNearestAdapter
variable {α : Type u} {ι : Type v} {decode : α → Option ℝ}
  {exact : ι → ℝ} {run : ι → α} {S : ℝ → Prop} {guard : ι → Prop}

theorem source_nearest (h : FiniteNearestAdapter decode exact run S guard)
    {i : ι} (hg : guard i) :
    ∃ y, decode (run i) = some y ∧ Nearest S (exact i) y := by
  obtain ⟨y, hy, hn⟩ := h.nearest i hg
  exact ⟨y, hy, (Nearest.congr h.represents).mp hn⟩

/-- Instantiates relation-based analyses for every nearest result. No equality
with an arbitrary Classical.choose selector is asserted. -/
theorem transfer (h : FiniteNearestAdapter decode exact run S guard)
    {P : ℝ → ℝ → Prop} (hp : ∀ x y, Nearest S x y → P x y)
    {i : ι} (hg : guard i) :
    ∃ y, decode (run i) = some y ∧ P (exact i) y := by
  obtain ⟨y, hy, hn⟩ := h.source_nearest hg
  exact ⟨y, hy, hp _ _ hn⟩

theorem selected_off_ties (h : FiniteNearestAdapter decode exact run S guard)
    (select : ℝ → ℝ) {i : ι} (hg : guard i)
    (hs : Nearest S (exact i) (select (exact i))) (ht : NoNearestTie S (exact i)) :
    decode (run i) = some (select (exact i)) := by
  obtain ⟨y, hy, hn⟩ := h.source_nearest hg
  rw [hn.unique hs ht] at hy
  exact hy

/-- Exact selector transfer requires a common, uniquely selecting policy.
Normal mantissa parity and a subnormal-lattice rule can be supplied separately. -/
theorem selected_of_policy (h : FiniteNearestAdapter decode exact run S guard)
    (select : ℝ → ℝ) (policy : ℝ → ℝ → Prop)
    (uniquePolicy : ∀ x y z, Nearest S x y → Nearest S x z →
      policy x y → policy x z → y = z)
    {i : ι} (hg : guard i)
    (hs : Nearest S (exact i) (select (exact i))) (hsp : policy (exact i) (select (exact i)))
    (hp : ∀ y, decode (run i) = some y → policy (exact i) y) :
    decode (run i) = some (select (exact i)) := by
  obtain ⟨y, hy, hn⟩ := h.source_nearest hg
  rw [uniquePolicy _ _ _ hn hs (hp y hy) hsp] at hy
  exact hy

end FiniteNearestAdapter

/-- A local cell selector records strict-side choices and the supplied parity
choice at equality. The caller supplies the actual coordinate, grid and endpoints. -/
def CellChoice (coordinate midpoint left right : ℝ) (leftEven : Prop) (y : ℝ) : Prop :=
  (coordinate < midpoint → y = left) ∧
  (midpoint < coordinate → y = right) ∧
  (coordinate = midpoint → (leftEven → y = left) ∧ (¬ leftEven → y = right))

theorem CellChoice.ite (coordinate midpoint left right : ℝ) (leftEven : Prop) [Decidable leftEven] :
    CellChoice coordinate midpoint left right leftEven
      (if coordinate < midpoint then left else
        if midpoint < coordinate then right else if leftEven then left else right) := by
  classical
  constructor
  · intro h; simp [h]
  constructor
  · intro h; simp [h, (not_lt_of_ge h.le)]
  · intro h; subst coordinate; constructor <;> intro he <;> simp [he]

theorem CellChoice.map {coordinate midpoint left right y : ℝ} {leftEven : Prop}
    (h : CellChoice coordinate midpoint left right leftEven y) (f : ℝ → ℝ) :
    CellChoice coordinate midpoint (f left) (f right) leftEven (f y) :=
  ⟨fun hc => congrArg f (h.1 hc), fun hc => congrArg f (h.2.1 hc),
    fun hc => ⟨fun he => congrArg f ((h.2.2 hc).1 he),
      fun he => congrArg f ((h.2.2 hc).2 he)⟩⟩

theorem CellChoice.unique {coordinate midpoint left right y z : ℝ} {leftEven : Prop}
    (hy : CellChoice coordinate midpoint left right leftEven y)
    (hz : CellChoice coordinate midpoint left right leftEven z) : y = z := by
  classical
  rcases lt_trichotomy coordinate midpoint with h | h | h
  · exact (hy.1 h).trans (hz.1 h).symm
  · by_cases he : leftEven
    · exact ((hy.2.2 h).1 he).trans ((hz.2.2 h).1 he).symm
    · exact ((hy.2.2 h).2 he).trans ((hz.2.2 h).2 he).symm
  · exact (hy.2.1 h).trans (hz.2.1 h).symm

end NumericalAdapters
