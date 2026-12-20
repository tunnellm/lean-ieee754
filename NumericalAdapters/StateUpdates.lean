import NumericalAdapters.Representation
import NumericalAdapters.Schedule

/-! Representation-preserving copies, masks and simultaneous writes. New values
are supplied from the old state; these rules do not turn a sequential algorithm
into a simultaneous one. Structural constants require representation evidence. -/
namespace NumericalAdapters.StateUpdates
open scoped Classical

theorem update {ι A X : Type*} [DecidableEq ι] {rep : A → X → Prop}
    {stored : ι → A} {values : ι → X} (h : ∀ i, rep (stored i) (values i))
    (i : ι) {a : A} {x : X} (hx : rep a x) :
    ∀ j, rep (Function.update stored i a j) (Function.update values i x j) := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa using hx
  · simpa [Function.update_of_ne hj] using h j

def masked {ι A : Type*} (active : ι → Prop) [DecidablePred active]
    (old next : ι → A) (i : ι) : A := if active i then next i else old i

theorem masked_transfer {ι A X : Type*} {rep : A → X → Prop}
    (active : ι → Prop) [DecidablePred active]
    {old : ι → A} {values : ι → X} {next : ι → A} {newValues : ι → X}
    (hold : ∀ i, rep (old i) (values i))
    (hnext : ∀ i, active i → rep (next i) (newValues i)) :
    ∀ i, rep (masked active old next i) (masked active values newValues i) := by
  intro i
  by_cases hi : active i
  · simpa [masked,hi] using hnext i hi
  · simpa [masked,hi] using hold i

theorem matrix_reindex {A ι κ μ ν : Type*} {decode : A → Option ℝ}
    {stored : ι → κ → A} {values : ι → κ → ℝ} (h : MatrixRep decode stored values)
    (rows : μ → ι) (cols : ν → κ) :
    MatrixRep decode (fun i j => stored (rows i) (cols j))
      (fun i j => values (rows i) (cols j)) :=
  fun i => functionRep_reindex (h (rows i)) cols

theorem matrix_permute {A ι κ : Type*} {decode : A → Option ℝ}
    {stored : ι → κ → A} {values : ι → κ → ℝ} (h : MatrixRep decode stored values)
    (rows : Equiv.Perm ι) (cols : Equiv.Perm κ) :
    MatrixRep decode (fun i j => stored (rows i) (cols j))
      (fun i j => values (rows i) (cols j)) := matrix_reindex h rows cols

/-- A partial owner map assigns at most one write to a destination. Coverage
excludes overlapping write addresses, while `sound` excludes spurious owners. -/
structure WriteLayout (ι κ : Type*) where
  address : κ → ι
  owner : ι → Option κ
  covered : ∀ k, owner (address k) = some k
  sound : ∀ i k, owner i = some k → address k = i

theorem WriteLayout.injective {ι κ : Type*} (layout : WriteLayout ι κ) :
    Function.Injective layout.address := by
  intro a b hab
  apply Option.some.inj
  exact (layout.covered a).symm.trans ((congrArg layout.owner hab).trans (layout.covered b))

def simultaneous {ι κ A : Type*} (layout : WriteLayout ι κ)
    (write : (ι → A) → κ → A) (old : ι → A) (i : ι) : A :=
  match layout.owner i with
  | none => old i
  | some k => write old k

theorem simultaneous_written {ι κ A : Type*} (layout : WriteLayout ι κ)
    (write : (ι → A) → κ → A) (old : ι → A) (k : κ) :
    simultaneous layout write old (layout.address k) = write old k := by
  simp [simultaneous,layout.covered]

theorem simultaneous_untouched {ι κ A : Type*} (layout : WriteLayout ι κ)
    (write : (ι → A) → κ → A) (old : ι → A) {i : ι}
    (hi : layout.owner i = none) : simultaneous layout write old i = old i := by
  simp [simultaneous,hi]

theorem simultaneous_transfer {ι κ A X : Type*} {rep : A → X → Prop}
    (layout : WriteLayout ι κ) {writeA : (ι → A) → κ → A}
    {writeX : (ι → X) → κ → X} {guard : (ι → X) → κ → Prop}
    (step : ∀ a x, (∀ i, rep (a i) (x i)) →
      ∀ k, guard x k → rep (writeA a k) (writeX x k))
    {a : ι → A} {x : ι → X} (hr : ∀ i, rep (a i) (x i))
    (hg : ∀ k, guard x k) :
    ∀ i, rep (simultaneous layout writeA a i) (simultaneous layout writeX x i) := by
  intro i
  cases hi : layout.owner i with
  | none => simpa [simultaneous,hi] using hr i
  | some k => simpa [simultaneous,hi] using step a x hr k (hg k)

end NumericalAdapters.StateUpdates
