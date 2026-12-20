import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.List.Forall2

/-! Representation lifts over a backend's partial real decoder. Exact storage
is defined only on the decoder's representable domain; it performs no implicit
rounding. Backends are responsible for rejecting nonfinite values in decode. -/
noncomputable section
namespace NumericalAdapters
universe u v w

abbrev ScalarRep {α : Type u} (decode : α → Option ℝ) (a : α) (x : ℝ) : Prop :=
  decode a = some x

def Representable {α : Type u} (decode : α → Option ℝ) (x : ℝ) : Prop :=
  ∃ a, ScalarRep decode a x

abbrev FunctionRep {α : Type u} {ι : Type v} (decode : α → Option ℝ)
    (a : ι → α) (x : ι → ℝ) : Prop := ∀ i, ScalarRep decode (a i) (x i)

abbrev ListRep {α : Type u} (decode : α → Option ℝ)
    (a : List α) (x : List ℝ) : Prop := List.Forall₂ (ScalarRep decode) a x

abbrev MatrixRep {α : Type u} {ι : Type v} {κ : Type w}
    (decode : α → Option ℝ) (a : ι → κ → α) (x : ι → κ → ℝ) : Prop :=
  ∀ i j, ScalarRep decode (a i j) (x i j)

abbrev PairRep {α : Type u} (decode : α → Option ℝ)
    (a : α × α) (x : ℝ × ℝ) : Prop :=
  ScalarRep decode a.1 x.1 ∧ ScalarRep decode a.2 x.2

abbrev ComplexRep {α : Type u} (decode : α → Option ℝ)
    (a : α × α) (x : ℂ) : Prop :=
  PairRep decode a (x.re, x.im)

theorem scalarRep_representable {α : Type u} {decode : α → Option ℝ}
    {a : α} {x : ℝ} (h : ScalarRep decode a x) : Representable decode x := ⟨a, h⟩

theorem functionRep_reindex {α : Type u} {ι : Type v} {κ : Type w}
    {decode : α → Option ℝ} {a : ι → α} {x : ι → ℝ}
    (h : FunctionRep decode a x) (f : κ → ι) :
    FunctionRep decode (a ∘ f) (x ∘ f) := fun i => h (f i)

theorem listRep_map {α : Type u} {β : Type v} {decode : α → Option ℝ}
    (xs : List β) (a : β → α) (x : β → ℝ)
    (h : ∀ b ∈ xs, ScalarRep decode (a b) (x b)) :
    ListRep decode (xs.map a) (xs.map x) := by
  induction xs with
  | nil => exact .nil
  | cons b bs ih =>
      exact .cons (h b (by simp)) (ih (fun c hc => h c (by simp [hc])))

theorem listRep_length {α : Type u} {decode : α → Option ℝ}
    {a : List α} {x : List ℝ} (h : ListRep decode a x) : a.length = x.length :=
  h.length_eq

/-- Mathematical exact storage, restricted to values already in the decoder's range.
Concrete encoders can be supplied using their existing decoding soundness theorem. -/
def store {α : Type u} (decode : α → Option ℝ) (x : ℝ)
    (hx : Representable decode x) : α := Classical.choose hx

theorem store_rep {α : Type u} (decode : α → Option ℝ) (x : ℝ)
    (hx : Representable decode x) : ScalarRep decode (store decode x hx) x :=
  Classical.choose_spec hx

def storeFunction {α : Type u} {ι : Type v} (decode : α → Option ℝ) (x : ι → ℝ)
    (hx : ∀ i, Representable decode (x i)) : ι → α :=
  fun i => store decode (x i) (hx i)

theorem storeFunction_rep {α : Type u} {ι : Type v}
    (decode : α → Option ℝ) (x : ι → ℝ) (hx : ∀ i, Representable decode (x i)) :
    FunctionRep decode (storeFunction decode x hx) x := fun i => store_rep decode (x i) (hx i)

def storeMatrix {α : Type u} {ι : Type v} {κ : Type w}
    (decode : α → Option ℝ) (x : ι → κ → ℝ)
    (hx : ∀ i j, Representable decode (x i j)) : ι → κ → α :=
  fun i j => store decode (x i j) (hx i j)

theorem storeMatrix_rep {α : Type u} {ι : Type v} {κ : Type w}
    (decode : α → Option ℝ) (x : ι → κ → ℝ)
    (hx : ∀ i j, Representable decode (x i j)) :
    MatrixRep decode (storeMatrix decode x hx) x := fun i j => store_rep decode _ (hx i j)

def storeList {α : Type u} (decode : α → Option ℝ)
    (xs : List {x : ℝ // Representable decode x}) : List α :=
  xs.map (fun x => store decode x.1 x.2)

theorem storeList_rep {α : Type u} (decode : α → Option ℝ)
    (xs : List {x : ℝ // Representable decode x}) :
    ListRep decode (storeList decode xs) (xs.map Subtype.val) :=
  listRep_map xs _ _ (fun x _ => store_rep decode x.1 x.2)

def storeComplex {α : Type u} (decode : α → Option ℝ) (x : ℂ)
    (hr : Representable decode x.re) (hi : Representable decode x.im) : α × α :=
  (store decode x.re hr, store decode x.im hi)

theorem storeComplex_rep {α : Type u} (decode : α → Option ℝ) (x : ℂ)
    (hr : Representable decode x.re) (hi : Representable decode x.im) :
    ComplexRep decode (storeComplex decode x hr hi) x :=
  ⟨store_rep decode x.re hr, store_rep decode x.im hi⟩

/-- Exact constants inherit the same domain restriction as every stored input. -/
theorem constantFunction_rep {α : Type u} {ι : Type v} {decode : α → Option ℝ}
    {a : α} {c : ℝ} (h : ScalarRep decode a c) :
    FunctionRep decode (fun _ : ι => a) (fun _ => c) := fun _ => h

end NumericalAdapters
