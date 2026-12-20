import NumericalAdapters.Scalar
import Mathlib.Data.List.Forall2

/-! Ordered finite folds with per-site guards, invariants and execution transfer. -/
namespace NumericalAdapters
universe u v w z

/-- Guards for exactly the states visited by a left fold. -/
def FoldGuards {σ : Type u} {β : Type v}
    (step : σ → β → σ) (guard : σ → β → Prop) (s : σ) : List β → Prop
  | [] => True
  | b :: bs => guard s b ∧ FoldGuards step guard (step s b) bs

/-- Initialization and preservation establish every site guard and the final invariant. -/
theorem foldGuards_of_invariant {σ : Type u} {β : Type v}
    {step : σ → β → σ} {guard : σ → β → Prop}
    {P : ℕ → σ → Prop} {input : β → Prop}
    (preserve : ∀ n s b, input b → P n s → guard s b ∧ P (n + 1) (step s b))
    {bs : List β} (hinputs : ∀ b ∈ bs, input b) {n : ℕ} {s : σ} (hinit : P n s) :
    FoldGuards step guard s bs ∧ P (n + bs.length) (bs.foldl step s) := by
  induction bs generalizing n s with
  | nil => simpa [FoldGuards] using hinit
  | cons b bs ih =>
    obtain ⟨hg, hp⟩ := preserve n s b (hinputs b (by simp)) hinit
    obtain ⟨hgs, hout⟩ := ih (fun c hc => hinputs c (by simp [hc])) hp
    refine ⟨⟨hg, hgs⟩, ?_⟩
    simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hout

/-- A representation relation transfers a guarded left fold without rearranging its sites. -/
theorem foldl_transfer {α : Type u} {σ : Type v} {γ : Type w} {β : Type z}
    {execute : α → γ → α} {step : σ → β → σ} {guard : σ → β → Prop}
    {rep : α → σ → Prop} {inputRep : γ → β → Prop}
    (realize : ∀ a s c b, rep a s → inputRep c b → guard s b →
      rep (execute a c) (step s b))
    {cs : List γ} {bs : List β} (hinputs : List.Forall₂ inputRep cs bs)
    {a : α} {s : σ} (hinit : rep a s) (hguards : FoldGuards step guard s bs) :
    rep (cs.foldl execute a) (bs.foldl step s) := by
  induction hinputs generalizing a s with
  | nil => exact hinit
  | cons hcb htail ih =>
    exact ih (realize _ _ _ _ hinit hcb hguards.1) hguards.2


/-- Weaken each visited guard without changing the computed states. -/
theorem foldGuards_implication {σ : Type u} {β : Type v}
    (step : σ → β → σ) (g h : σ → β → Prop)
    (hb : ∀ s x, g s x → h s x) (s : σ) (xs : List β)
    (hg : FoldGuards step g s xs) : FoldGuards step h s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons x xs ih => exact ⟨hb s x hg.1, ih _ hg.2⟩

/-- The second chunk begins at the computed output of the first chunk. -/
theorem foldGuards_append {σ : Type u} {β : Type v}
    (step : σ → β → σ) (guard : σ → β → Prop) (s : σ) (cs ds : List β) :
    FoldGuards step guard s (cs ++ ds) ↔
      FoldGuards step guard s cs ∧ FoldGuards step guard (cs.foldl step s) ds := by
  induction cs generalizing s with
  | nil => simp [FoldGuards]
  | cons c cs ih =>
      simp only [List.cons_append, FoldGuards, List.foldl_cons, ih, and_assoc]

/-- A bounded preservation premise suffices for a fold entirely within that bound. -/
theorem foldGuards_of_bounded_invariant {σ : Type u} {β : Type v}
    {step : σ → β → σ} {guard : σ → β → Prop}
    {P : ℕ → σ → Prop} {input : β → Prop} {limit : ℕ}
    (preserve : ∀ n s b, n < limit → input b → P n s →
      guard s b ∧ P (n + 1) (step s b))
    {bs : List β} (hinputs : ∀ b ∈ bs, input b)
    {n : ℕ} {s : σ} (hlen : n + bs.length ≤ limit) (hinit : P n s) :
    FoldGuards step guard s bs ∧ P (n + bs.length) (bs.foldl step s) := by
  induction bs generalizing n s with
  | nil => simpa [FoldGuards] using hinit
  | cons b bs ih =>
    have hn : n < limit := by simp only [List.length_cons] at hlen; omega
    obtain ⟨hg, hp⟩ := preserve n s b hn (hinputs b (by simp)) hinit
    obtain ⟨hgs, hout⟩ := ih (fun c hc => hinputs c (by simp [hc]))
      (by simp only [List.length_cons] at hlen; omega) hp
    refine ⟨⟨hg, hgs⟩, ?_⟩
    simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hout

end NumericalAdapters
