import NumericalAdapters.Fold
import NumericalAdapters.Decisions
import Mathlib.Data.Tree.Basic
import Batteries.Data.Fin.Fold

/-! Representation-based transfer for the supplied evaluation schedule. Guards
are checked at visited rounded states. Ordered folds and branch rules are reused;
tree/recurrence rules do not reassociate operations or change formats/modes. -/
namespace NumericalAdapters.Schedule
universe u v w z
open scoped Classical

def RefinesOn {α σ β τ : Type*} (input : α → σ → Prop) (output : β → τ → Prop)
    (execute : α → β) (step : σ → τ) (guard : σ → Prop) : Prop :=
  ∀ a s, input a s → guard s → output (execute a) (step s)

theorem RefinesOn.sequence {α σ β τ γ υ : Type*}
    {input : α → σ → Prop} {middle : β → τ → Prop} {output : γ → υ → Prop}
    {first : α → β} {second : β → γ} {s1 : σ → τ} {s2 : τ → υ}
    {g1 : σ → Prop} {g2 : τ → Prop}
    (h1 : RefinesOn input middle first s1 g1) (h2 : RefinesOn middle output second s2 g2) :
    RefinesOn input output (second ∘ first) (s2 ∘ s1) (fun s => g1 s ∧ g2 (s1 s)) :=
  fun a s ha hg => h2 _ _ (h1 a s ha hg.1) hg.2

theorem RefinesOn.congr {α σ β τ : Type*}
    {input : α → σ → Prop} {output : β → τ → Prop}
    {execute other : α → β} {step : σ → τ} {guard : σ → Prop}
    (h : RefinesOn input output execute step guard)
    (he : ∀ a s, input a s → guard s → other a = execute a) :
    RefinesOn input output other step guard := by
  intro a s ha hg
  rw [he a s ha hg]
  exact h a s ha hg

theorem branch_transfer {α σ β τ : Type*} {input : α → σ → Prop} {output : β → τ → Prop}
    {decision : α → Option Bool} {predicate gd gy gn : σ → Prop}
    {yes no : α → β} {sy sn : σ → τ}
    (hd : Decisions.On input decision predicate gd)
    (hy : RefinesOn input output yes sy gy) (hn : RefinesOn input output no sn gn)
    {a : α} {s : σ} (ha : input a s)
    (hg : gd s ∧ (predicate s → gy s) ∧ (¬predicate s → gn s)) :
    ∃ b, Decisions.branch (decision a) (some (yes a)) (some (no a)) = some b ∧
      output b (if predicate s then sy s else sn s) := by
  classical
  exact hd.branch_transfer ha hg.1
    (fun hp => hy a s ha (hg.2.1 hp)) (fun hp => hn a s ha (hg.2.2 hp))

def recurrence {σ : Type*} (step : ℕ → σ → σ) (initial : σ) : ℕ → σ
  | 0 => initial
  | n + 1 => step n (recurrence step initial n)

theorem recurrence_transfer {α σ : Type*} {rep : α → σ → Prop}
    {run : ℕ → α → α} {step : ℕ → σ → σ} {guard : ℕ → σ → Prop}
    (hr : ∀ k a s, rep a s → guard k s → rep (run k a) (step k s))
    {a : α} {s : σ} (ha : rep a s) (n : ℕ)
    (hg : ∀ k, k < n → guard k (recurrence step s k)) :
    rep (recurrence run a n) (recurrence step s n) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
      exact hr n _ _ (ih (fun k hk => hg k (Nat.lt_trans hk (Nat.lt_succ_self n))))
        (hg n (Nat.lt_succ_self n))

/-- The existing mathlib tree is used in the same child order at both sides. -/
def evalTree {label σ : Type*} (node : label → σ → σ → σ) (empty : σ) : Tree label → σ
  | .nil => empty
  | .node a left right => node a (evalTree node empty left) (evalTree node empty right)

def TreeGuards {label σ : Type*} (node : label → σ → σ → σ)
    (guard : label → σ → σ → Prop) (empty : σ) : Tree label → Prop
  | .nil => True
  | .node a left right =>
      TreeGuards node guard empty left ∧ TreeGuards node guard empty right ∧
        guard a (evalTree node empty left) (evalTree node empty right)

theorem tree_transfer {label α σ : Type*} {rep : α → σ → Prop}
    {run : label → α → α → α} {node : label → σ → σ → σ}
    {guard : label → σ → σ → Prop}
    (hr : ∀ l a b x y, rep a x → rep b y → guard l x y →
      rep (run l a b) (node l x y))
    {emptyA : α} {emptyS : σ} (he : rep emptyA emptyS)
    (t : Tree label) (hg : TreeGuards node guard emptyS t) :
    rep (evalTree run emptyA t) (evalTree node emptyS t) := by
  induction t with
  | nil => exact he
  | node l left right ihl ihr => exact hr l _ _ _ _ (ihl hg.1) (ihr hg.2.1) hg.2.2

theorem RefinesOn.function_lift {ι α σ β τ : Type*}
    {input : α → σ → Prop} {output : β → τ → Prop}
    {execute : ι → α → β} {step : ι → σ → τ} {guard : ι → σ → Prop}
    (h : ∀ i, RefinesOn input output (execute i) (step i) (guard i))
    {a : ι → α} {s : ι → σ} (ha : ∀ i, input (a i) (s i)) (hg : ∀ i, guard i (s i)) :
    ∀ i, output (execute i (a i)) (step i (s i)) := fun i => h i _ _ (ha i) (hg i)

theorem pointwise_reindex {ι κ α σ : Type*} {rep : α → σ → Prop}
    {a : ι → α} {s : ι → σ} (h : ∀ i, rep (a i) (s i)) (f : κ → ι) :
    ∀ k, rep (a (f k)) (s (f k)) := fun k => h (f k)

theorem RefinesOn.matrix_entries {ι κ α σ β τ : Type*}
    {input : α → σ → Prop} {output : β → τ → Prop}
    {execute : ι → κ → α → β} {step : ι → κ → σ → τ} {guard : ι → κ → σ → Prop}
    (h : ∀ i j, RefinesOn input output (execute i j) (step i j) (guard i j))
    {a : ι → κ → α} {s : ι → κ → σ}
    (ha : ∀ i j, input (a i j) (s i j)) (hg : ∀ i j, guard i j (s i j)) :
    ∀ i j, output (execute i j (a i j)) (step i j (s i j)) :=
  fun i => RefinesOn.function_lift (h i) (ha i) (hg i)

/-- Fin.foldl is the existing ordered list fold over finRange; reuse its
representation theorem rather than defining a second finite-loop model. -/
theorem finFold_transfer {α σ : Type*} {n : ℕ} {rep : α → σ → Prop}
    {run : α → Fin n → α} {step : σ → Fin n → σ} {guard : σ → Fin n → Prop}
    (hr : ∀ a s i, rep a s → guard s i → rep (run a i) (step s i))
    {a : α} {s : σ} (ha : rep a s)
    (hg : FoldGuards step guard s (List.finRange n)) :
    rep (Fin.foldl n run a) (Fin.foldl n step s) := by
  have hi : ∀ xs : List (Fin n), List.Forall₂ (fun i j => i = j) xs xs := by
    intro xs
    induction xs with
    | nil => exact .nil
    | cons i xs ih => exact .cons rfl ih
  rw [Fin.foldl_eq_foldl_finRange, Fin.foldl_eq_foldl_finRange]
  exact foldl_transfer (inputRep := fun i j : Fin n => i = j)
    (fun a s i j ha hij hg => by subst j; exact hr a s i ha hg)
    (hi _) ha hg



/-- Initialization and bounded preservation discharge all visited recurrence guards. -/
theorem recurrence_guards_of_invariant {σ : Type*}
    {step : ℕ → σ → σ} {guard : ℕ → σ → Prop} {P : ℕ → σ → Prop}
    {initial : σ} (n : ℕ) (hinit : P 0 initial)
    (preserve : ∀ k s, k < n → P k s → guard k s ∧ P (k + 1) (step k s)) :
    (∀ k, k < n → guard k (recurrence step initial k)) ∧
      P n (recurrence step initial n) := by
  have hp : ∀ k, k ≤ n → P k (recurrence step initial k) := by
    intro k
    induction k with
    | zero => intro _; exact hinit
    | succ k ih =>
      intro hk
      exact (preserve k _ (by omega) (ih (by omega))).2
  exact ⟨fun k hk => (preserve k _ hk (hp k (Nat.le_of_lt hk))).1, hp n le_rfl⟩

/-- Combine invariant-derived guards with the existing execution transfer rule. -/
theorem recurrence_transfer_of_invariant {α σ : Type*} {rep : α → σ → Prop}
    {run : ℕ → α → α} {step : ℕ → σ → σ} {guard : ℕ → σ → Prop}
    {P : ℕ → σ → Prop}
    (hr : ∀ k a s, rep a s → guard k s → rep (run k a) (step k s))
    {a : α} {s : σ} (ha : rep a s) (n : ℕ) (hinit : P 0 s)
    (preserve : ∀ k s, k < n → P k s → guard k s ∧ P (k + 1) (step k s)) :
    rep (recurrence run a n) (recurrence step s n) ∧ P n (recurrence step s n) := by
  obtain ⟨hg, hp⟩ := recurrence_guards_of_invariant n hinit preserve
  exact ⟨recurrence_transfer hr ha n hg, hp⟩

end NumericalAdapters.Schedule
