import Mathlib.Tactic
import Mathlib.Data.List.FinRange

/-! Guarded decision refinement is parameterized by a representation relation.
The semantic state may include zero signs or exception classes. An optional
decision keeps unordered/domain exits visible; real decoding alone cannot
justify a sign-bit branch at zero. -/
noncomputable section
namespace NumericalAdapters.Decisions
universe u v w z
open scoped Classical

structure On {α : Type u} {σ : Type v}
    (rep : α → σ → Prop) (run : α → Option Bool)
    (predicate : σ → Prop) (guard : σ → Prop) : Prop where
  value : ∀ a s, rep a s → guard s → run a = some (decide (predicate s))

theorem On.weaken {α : Type u} {σ : Type v} {rep : α → σ → Prop}
    {run : α → Option Bool} {predicate guard smaller : σ → Prop}
    (h : On rep run predicate guard) (hg : ∀ s, smaller s → guard s) :
    On rep run predicate smaller := ⟨fun a s hs hg' => h.value a s hs (hg s hg')⟩

def branch {β : Type w} (decision : Option Bool) (yes no : Option β) : Option β :=
  decision.bind (fun b => if b then yes else no)

theorem On.branch_eq {α : Type u} {σ : Type v} {β : Type w}
    {rep : α → σ → Prop} {run : α → Option Bool} {predicate guard : σ → Prop}
    (h : On rep run predicate guard) {a : α} {s : σ} (hs : rep a s) (hg : guard s)
    (yes no : Option β) :
    branch (run a) yes no = if predicate s then yes else no := by
  rw [h.value a s hs hg]
  by_cases hp : predicate s <;> simp [branch, hp]

theorem On.branch_transfer {α : Type u} {σ : Type v} {β : Type w} {τ : Type z}
    {rep : α → σ → Prop} {run : α → Option Bool} {predicate guard : σ → Prop}
    (h : On rep run predicate guard) {a : α} {s : σ} (hs : rep a s) (hg : guard s)
    {out : β → τ → Prop} {yes no : β} {y n : τ}
    (hy : predicate s → out yes y) (hn : ¬predicate s → out no n) :
    ∃ result, branch (run a) (some yes) (some no) = some result ∧
      out result (if predicate s then y else n) := by
  rw [h.branch_eq hs hg]
  by_cases hp : predicate s
  · exact ⟨yes, by simp [hp], by simpa [hp] using hy hp⟩
  · exact ⟨no, by simp [hp], by simpa [hp] using hn hp⟩

/-- Short circuit: the second decision is issued only when the first is true.
The second guard is required at precisely that branch. -/
def shortAnd {α : Type u} (first second : α → Option Bool) (a : α) : Option Bool :=
  (first a).bind (fun b => if b then second a else some false)

theorem On.shortAnd {α : Type u} {σ : Type v} {rep : α → σ → Prop}
    {first second : α → Option Bool} {p q g1 g2 : σ → Prop}
    (h1 : On rep first p g1) (h2 : On rep second q g2) :
    On rep (Decisions.shortAnd first second) (fun s => p s ∧ q s)
      (fun s => g1 s ∧ (p s → g2 s)) := by
  constructor
  intro a s hs hg
  unfold Decisions.shortAnd
  rw [h1.value a s hs hg.1]
  by_cases hp : p s
  · simpa [hp] using h2.value a s hs (hg.2 hp)
  · simp [hp]

/-- This same rule lifts finite comparisons, abs-order swaps, pivot selections
and stopping decisions. It transfers a supplied invariant, not termination. -/
theorem On.invariant_after_branch {α : Type u} {σ : Type v} {β : Type w}
    {rep : α → σ → Prop} {run : α → Option Bool} {predicate guard : σ → Prop}
    (h : On rep run predicate guard) {a : α} {s : σ} (hs : rep a s) (hg : guard s)
    {yes no : β} {P : β → Prop}
    (hy : predicate s → P yes) (hn : ¬predicate s → P no) :
    ∃ result, branch (run a) (some yes) (some no) = some result ∧ P result := by
  obtain ⟨r, hr, hp⟩ := h.branch_transfer hs hg
    (out := fun r (_ : Unit) => P r) (y := ()) (n := ()) hy hn
  exact ⟨r, hr, hp⟩

theorem On.stop_iff {α : Type u} {σ : Type v} {rep : α → σ → Prop}
    {run : α → Option Bool} {predicate guard : σ → Prop}
    (h : On rep run predicate guard) {a : α} {s : σ} (hs : rep a s) (hg : guard s) :
    run a = some true ↔ predicate s := by
  rw [h.value a s hs hg]
  simp

def compareExchange {α : Type u} (run : α × α → Option Bool) (a : α × α) :
    Option (α × α) := branch (run a) (some a) (some (a.2, a.1))

theorem On.compareExchange {α : Type u} {σ : Type v} {rep : α → σ → Prop}
    {run : α × α → Option Bool} {predicate guard : σ × σ → Prop}
    (h : On (fun a s => rep a.1 s.1 ∧ rep a.2 s.2) run predicate guard)
    {a : α × α} {s : σ × σ} (hs : rep a.1 s.1 ∧ rep a.2 s.2) (hg : guard s) :
    ∃ b, Decisions.compareExchange run a = some b ∧
      let chosen := if predicate s then s else (s.2, s.1)
      rep b.1 chosen.1 ∧ rep b.2 chosen.2 :=
  h.branch_transfer hs hg
    (out := fun (b : α × α) (t : σ × σ) => rep b.1 t.1 ∧ rep b.2 t.2)
    (fun _ => hs) (fun _ => ⟨hs.2, hs.1⟩)

theorem branch_none {β : Type w} (yes no : Option β) :
    branch none yes no = none := rfl


/-- Combine total finite decisions without requiring a decision on an abstract
infinite domain. Every coordinate is covered, including the empty domain. -/
def allFin (n : ℕ) (test : Fin n → Bool) : Bool := (List.finRange n).all test

theorem allFin_eq_decide (n : ℕ) (test : Fin n → Bool) (predicate : Fin n → Prop)
    [DecidablePred predicate] (agreement : ∀ i,test i=decide (predicate i)) :
    allFin n test=decide (∀ i,predicate i) := by
  have ht : allFin n test=true ↔ ∀ i,predicate i := by
    simp only [allFin,List.all_eq_true,agreement,decide_eq_true_eq,List.mem_finRange,true_implies]
  by_cases hp : ∀ i,predicate i
  · rw [ht.mpr hp]
    simp [hp]
  · have hf : allFin n test=false := Bool.eq_false_iff.mpr (fun h => hp (ht.mp h))
    simp [hf,hp]
end NumericalAdapters.Decisions
