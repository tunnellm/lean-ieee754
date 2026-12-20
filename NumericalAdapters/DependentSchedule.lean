import NumericalAdapters.StateUpdates
import Mathlib.Data.Fin.Rev

/-! Descending finite schedules and supplied, dimension-dependent block lists.
Local rules are applied to the computed tail, not to an exact idealized tail. -/
namespace NumericalAdapters.DependentSchedule

def descending {A : Type*} (n : ℕ) (step : A → Fin n → A) (initial : A) : A :=
  Fin.foldl n (fun a i => step a i.rev) initial

theorem descending_transfer {A X : Type*} {n : ℕ} {rep : A → X → Prop}
    {run : A → Fin n → A} {step : X → Fin n → X} {guard : X → Fin n → Prop}
    (hr : ∀ a x i, rep a x → guard x i → rep (run a i) (step x i))
    {a : A} {x : X} (ha : rep a x)
    (hg : FoldGuards (fun x i => step x i.rev) (fun x i => guard x i.rev)
      x (List.finRange n)) :
    rep (descending n run a) (descending n step x) :=
  Schedule.finFold_transfer (fun a x i h g => hr a x i.rev h g) ha hg

/-- The state family can include matrices whose dimension is the sum of blocks. -/
def blocks {S : List ℕ → Type*} (initial : S [])
    (step : ∀ (b : ℕ) (bs : List ℕ), S bs → S (b::bs)) : (bs : List ℕ) → S bs
  | [] => initial
  | b::bs => step b bs (blocks initial step bs)

def BlockGuards {S : List ℕ → Type*} (initial : S [])
    (step : ∀ (b : ℕ) (bs : List ℕ), S bs → S (b::bs)) (guard : ∀ (b : ℕ) (bs : List ℕ), S bs → Prop) : List ℕ → Prop
  | [] => True
  | b::bs => BlockGuards initial step guard bs ∧ guard b bs (blocks initial step bs)

theorem blocks_transfer {A X : List ℕ → Type*} {rep : ∀ bs, A bs → X bs → Prop}
    {a : A []} {x : X []} {run : ∀ (b : ℕ) (bs : List ℕ), A bs → A (b::bs)}
    {step : ∀ (b : ℕ) (bs : List ℕ), X bs → X (b::bs)} {guard : ∀ (b : ℕ) (bs : List ℕ), X bs → Prop}
    (ha : rep [] a x)
    (hr : ∀ b bs a x, rep bs a x → guard b bs x → rep (b::bs) (run b bs a) (step b bs x))
    (bs : List ℕ) (hg : BlockGuards x step guard bs) :
    rep bs (blocks a run bs) (blocks x step bs) := by
  induction bs with
  | nil => exact ha
  | cons b bs ih => exact hr b bs _ _ (ih hg.1) hg.2

/-- Reindex dimensions using a proved equality, without changing stored values. -/
theorem cast_rep {A X : ℕ → Type*} (rep : ∀ n, A n → X n → Prop)
    {n m : ℕ} (h : n = m) {a : A n} {x : X n} (hr : rep n a x) :
    rep m (h ▸ a) (h ▸ x) := by
  subst m
  exact hr

theorem vector_join {F : Type*} {m n : ℕ} {decode : F → Option ℝ}
    {left : Fin m → F} {right : Fin n → F} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hl : FunctionRep decode left x) (hr : FunctionRep decode right y) :
    FunctionRep decode (Fin.addCases left right) (Fin.addCases x y) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa using hl j
  · simpa using hr j

theorem matrix_join_rows {F : Type*} {m n : ℕ} {κ : Type*}
    {decode : F → Option ℝ} {top : Fin m → κ → F} {bottom : Fin n → κ → F}
    {x : Fin m → κ → ℝ} {y : Fin n → κ → ℝ}
    (ht : MatrixRep decode top x) (hb : MatrixRep decode bottom y) :
    MatrixRep decode (Fin.addCases top bottom) (Fin.addCases x y) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa using ht j
  · simpa using hb j

theorem vector_split {F : Type*} {m n : ℕ} {decode : F → Option ℝ}
    {a : Fin (m+n) → F} {x : Fin (m+n) → ℝ} (h : FunctionRep decode a x) :
    FunctionRep decode (fun i : Fin m => a (Fin.castAdd n i))
      (fun i => x (Fin.castAdd n i)) ∧
    FunctionRep decode (fun j : Fin n => a (Fin.natAdd m j))
      (fun j => x (Fin.natAdd m j)) :=
  ⟨functionRep_reindex h (Fin.castAdd n),functionRep_reindex h (Fin.natAdd m)⟩

theorem split_join {F : Type*} {m n : ℕ} (a : Fin (m+n) → F) :
    Fin.addCases (fun i => a (Fin.castAdd n i)) (fun j => a (Fin.natAdd m j)) = a := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

end NumericalAdapters.DependentSchedule
