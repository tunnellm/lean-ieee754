import FP.Adapters.Profiles
import NumericalAdapters.Nearest
import NumericalAdapters.Fold

/-! One fused rounding of x*y+z, with independent relative/mixed profiles.
Fused dot transfer preserves a left fold with one FMA call per term; it never
replaces a separately rounded product. Residual underflow remains explicit. -/
noncomputable section
namespace FP.Adapters.Fused
open NumericalAdapters

def exact (i : ℝ × ℝ × ℝ) : ℝ := i.1 * i.2.1 + i.2.2

theorem relative_profile {round : ℝ → ℝ} {guard : ℝ → Prop} {u : ℝ}
    (h : RelativeProfile id round guard (fun _ => u)) :
    RelativeProfile exact (fun i => round (exact i)) (fun i => guard (exact i))
      (fun _ => u) := h.comap exact

theorem mixed_profile {round : ℝ → ℝ} {guard : ℝ → Prop} {u eta : ℝ}
    (h : MixedProfile id round guard (fun _ => u) (fun _ => eta)) :
    MixedProfile exact (fun i => round (exact i)) (fun i => guard (exact i))
      (fun _ => u) (fun _ => eta) := h.comap exact

theorem execution_relative {α : Type*} {execute : ℝ × ℝ × ℝ → α}
    {decode : α → Option ℝ} {model : ℝ × ℝ × ℝ → ℝ} {guard : ℝ × ℝ × ℝ → Prop}
    {u : ℝ} (hr : OperationRealizesOn execute decode model guard)
    (he : RelativeProfile exact model guard (fun _ => u))
    {i : ℝ × ℝ × ℝ} (hg : guard i) :
    ∃ z, decode (execute i) = some z ∧ FP.RelativeError u (exact i) z :=
  hr.transfer he i hg

theorem execution_mixed {α : Type*} {execute : ℝ × ℝ × ℝ → α}
    {decode : α → Option ℝ} {model : ℝ × ℝ × ℝ → ℝ} {guard : ℝ × ℝ × ℝ → Prop}
    {u eta : ℝ} (hr : OperationRealizesOn execute decode model guard)
    (he : MixedProfile exact model guard (fun _ => u) (fun _ => eta))
    {i : ℝ × ℝ × ℝ} (hg : guard i) :
    ∃ z, decode (execute i) = some z ∧ FP.MixedError u eta (exact i) z :=
  hr.transfer he i hg

def dotStep {α : Type*} (fma : α → α → α → α) (s : α) (xy : α × α) : α :=
  fma xy.1 xy.2 s

theorem dot_transfer {α : Type*} {decode : α → Option ℝ}
    {run : α → α → α → α} {model : ℝ → ℝ → ℝ → ℝ}
    {guard : ℝ × ℝ × ℝ → Prop}
    (hr : ∀ a b c x y z, decode a = some x → decode b = some y → decode c = some z →
      guard (x, y, z) → decode (run a b c) = some (model x y z))
    {cs : List (α × α)} {xs : List (ℝ × ℝ)}
    (hi : List.Forall₂ (fun a x => decode a.1 = some x.1 ∧ decode a.2 = some x.2) cs xs)
    {a : α} {s : ℝ} (ha : decode a = some s)
    (hg : FoldGuards (dotStep model) (fun s x => guard (x.1, x.2, s)) s xs) :
    decode (cs.foldl (dotStep run) a) = some (xs.foldl (dotStep model) s) := by
  apply foldl_transfer (rep := fun a s => decode a = some s)
    (inputRep := fun a x => decode a.1 = some x.1 ∧ decode a.2 = some x.2)
    (guard := fun s x => guard (x.1, x.2, s)) _ hi ha hg
  intro a s c x ha hc hg
  exact hr c.1 c.2 a x.1 x.2 s hc.1 hc.2 ha hg

def countedDot (fma : ℝ → ℝ → ℝ → ℝ) : ℝ × ℕ → List (ℝ × ℝ) → ℝ × ℕ
  | s, [] => s
  | s, xy :: xs => countedDot fma (fma xy.1 xy.2 s.1, s.2 + 1) xs

theorem countedDot_value (fma : ℝ → ℝ → ℝ → ℝ) (s : ℝ × ℕ) (xs : List (ℝ × ℝ)) :
    (countedDot fma s xs).1 = xs.foldl (dotStep fma) s.1 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem countedDot_count (fma : ℝ → ℝ → ℝ → ℝ) (s : ℝ × ℕ) (xs : List (ℝ × ℝ)) :
    (countedDot fma s xs).2 = s.2 + xs.length := by
  induction xs generalizing s with
  | nil => simp [countedDot]
  | cons x xs ih =>
      rw [countedDot, ih]
      simp only [List.length_cons]
      omega

theorem exact_product_residual {S : ℝ → Prop} {x y p e : ℝ}
    (hn : Nearest S (x * y - p) e) (hp : S (x * y - p)) :
    p + e = x * y := by
  rw [hn.eq_self hp]
  ring

theorem bounded_product_residual {x y p e u eta : ℝ}
    (h : FP.MixedError u eta (x * y - p) e) :
    |p + e - x * y| ≤ u * |x * y - p| + eta := by
  have he : p + e - x * y = e - (x * y - p) := by ring
  rw [he]
  exact h

end FP.Adapters.Fused
