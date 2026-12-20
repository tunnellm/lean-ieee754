import NumericalAdapters.VectorKernels
import NumericalAdapters.StateUpdates

/-! Coupled classical Gram–Schmidt execution with first-product dots.
The residual is one dot of `[1,-r₀ⱼ,…]` with `[aᵢⱼ,qᵢ₀,…]`, not
a separately rounded subtraction. No orthogonality or nonbreakdown is assumed
by execution transfer. Arithmetic error profiles remain the suppliers' job. -/
noncomputable section
namespace NumericalAdapters.Algorithms.CGS
open Reduction

structure Ops (F : Type) where
  zero : F
  one : F
  add : F → F → F
  mul : F → F → F
  neg : F → F
  div : F → F → F
  sqrt : F → F

abbrev State (F : Type) (m n : ℕ) :=
  (Fin m → Fin n → F) × (Fin n → Fin n → F)

def coeff {F : Type} (o : Ops F) {n : ℕ}
    (R : Fin n → Fin n → F) (j : Fin n) : Fin (j.val+1) → F :=
  fun t => if h : t.val = 0 then o.one else o.neg (R ⟨t.val-1,by omega⟩ j)

def row {F : Type} {m n : ℕ} (A Q : Fin m → Fin n → F)
    (i : Fin m) (j : Fin n) : Fin (j.val+1) → F :=
  fun t => if h : t.val = 0 then A i j else Q i ⟨t.val-1,by omega⟩

def roff {F : Type} (o : Ops F) {m n : ℕ} (A Q : Fin m → Fin n → F)
    (R : Fin n → Fin n → F) (j : Fin n) : Fin n → Fin n → F :=
  fun i k => if k = j ∧ i.val < j.val then
    sequentialDot o.zero o.add o.mul m (fun r => Q r i) (fun r => A r j)
    else R i k

def residual {F : Type} (o : Ops F) {m n : ℕ} (A Q : Fin m → Fin n → F)
    (R : Fin n → Fin n → F) (j : Fin n) : Fin m → F :=
  fun i => sequentialDot o.zero o.add o.mul (j.val+1) (coeff o R j) (row A Q i j)

def norm {F : Type} (o : Ops F) {m : ℕ} (v : Fin m → F) : F :=
  VectorKernels.normRun o.zero o.add o.mul o.sqrt m v

def step {F : Type} (o : Ops F) {m n : ℕ} (A : Fin m → Fin n → F)
    (s : State F m n) (j : Fin n) : State F m n :=
  let Roff := roff o A s.1 s.2 j
  let v := residual o A s.1 Roff j
  let d := norm o v
  (fun i => StateUpdates.masked (· = j) (s.1 i) (fun _ => o.div (v i) d),
   fun i => StateUpdates.masked (· = j) (s.2 i)
     (fun k => if i = j then d else Roff i k))

def aux {F : Type} (o : Ops F) {m n : ℕ} (A : Fin m → Fin n → F) :
    ℕ → State F m n
  | 0 => (fun _ _ => o.zero,fun _ _ => o.zero)
  | t+1 => if h : t < n then step o A (aux o A t) ⟨t,h⟩ else aux o A t

def StateRep {F : Type} (decode : F → Option ℝ) {m n : ℕ}
    (s : State F m n) (v : State ℝ m n) : Prop :=
  MatrixRep decode s.1 v.1 ∧ MatrixRep decode s.2 v.2

/-- Guards refer to computed operands after each preceding phase. The square
root and division guards can impose nonnegative/nonzero or stronger margins. -/
def Sites (o : Ops ℝ) (g : ScalarGuards) (gs : ℝ → Prop)
    (gd : ℝ → ℝ → Prop) {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (s : State ℝ m n) (j : Fin n) : Prop :=
  (∀ i : Fin n, i.val < j.val →
    DotGuards ⟨o.add,o.mul⟩ g m (fun r => s.1 r i) (fun r => A r j)) ∧
  let Roff := roff o A s.1 s.2 j
  let v := residual o A s.1 Roff j
  (∀ i, DotGuards ⟨o.add,o.mul⟩ g (j.val+1) (coeff o Roff j) (row A s.1 i j)) ∧
  DotGuards ⟨o.add,o.mul⟩ g m v v ∧
  gs (sequentialDot o.zero o.add o.mul m v v) ∧
  ∀ i, gd (v i) (norm o v)

section Transfer
variable {F : Type} (decode : F → Option ℝ) (o : Ops F) (r : Ops ℝ)
  (g : ScalarGuards) (gs : ℝ → Prop) (gd : ℝ → ℝ → Prop)
  (hz : decode o.zero = some 0) (hrz : r.zero = 0)
  (hone : decode o.one = some r.one)
  (hneg : ∀ a x, decode a = some x → decode (o.neg a) = some (r.neg x))
  (hops : RealizesOn ⟨decode,o.add,o.mul⟩ ⟨r.add,r.mul⟩ g)
  (hsqrt : ∀ a x, decode a = some x → gs x → decode (o.sqrt a) = some (r.sqrt x))
  (hdiv : ∀ a b x y, decode a = some x → decode b = some y → gd x y →
    decode (o.div a b) = some (r.div x y))

include hz hrz hops in
theorem dot_transfer (n : ℕ) (a b : Fin n → F) (x y : Fin n → ℝ)
    (hx : FunctionRep decode a x) (hy : FunctionRep decode b y)
    (hg : DotGuards ⟨r.add,r.mul⟩ g n x y) :
    decode (sequentialDot o.zero o.add o.mul n a b) =
      some (sequentialDot r.zero r.add r.mul n x y) := by
  rw [hrz]
  exact sequentialDot_transfer hops hz n a b x y hx hy hg

include hone hneg in
theorem coeff_transfer {n : ℕ} {a : Fin n → Fin n → F} {R : Fin n → Fin n → ℝ}
    (h : MatrixRep decode a R) (j : Fin n) :
    FunctionRep decode (coeff o a j) (coeff r R j) := by
  intro t
  by_cases ht : t.val = 0
  · simpa [coeff,ht] using hone
  · simpa [coeff,ht] using hneg _ _ (h ⟨t.val-1,by omega⟩ j)

theorem row_transfer {m n : ℕ} {a q : Fin m → Fin n → F} {A Q : Fin m → Fin n → ℝ}
    (ha : MatrixRep decode a A) (hq : MatrixRep decode q Q) (i : Fin m) (j : Fin n) :
    FunctionRep decode (row a q i j) (row A Q i j) := by
  intro t
  by_cases ht : t.val = 0
  · simpa [row,ht] using ha i j
  · simpa [row,ht] using hq i ⟨t.val-1,by omega⟩

include hz hrz hops in
theorem roff_transfer {m n : ℕ} {a q : Fin m → Fin n → F} {rr : Fin n → Fin n → F}
    {A Q : Fin m → Fin n → ℝ} {R : Fin n → Fin n → ℝ}
    (ha : MatrixRep decode a A) (hq : MatrixRep decode q Q) (hR : MatrixRep decode rr R)
    (j : Fin n) (hg : ∀ i : Fin n, i.val < j.val →
      DotGuards ⟨r.add,r.mul⟩ g m (fun k => Q k i) (fun k => A k j)) :
    MatrixRep decode (roff o a q rr j) (roff r A Q R j) := by
  intro i k
  by_cases hk : k = j ∧ i.val < j.val
  · simp only [roff,if_pos hk]
    exact dot_transfer decode o r g hz hrz hops m _ _ _ _ (fun k => hq k i)
      (fun k => ha k j) (hg i hk.2)
  · simpa only [roff,if_neg hk] using hR i k

include hz hrz hone hneg hops in
theorem residual_transfer {m n : ℕ} {a q : Fin m → Fin n → F} {rr : Fin n → Fin n → F}
    {A Q : Fin m → Fin n → ℝ} {R : Fin n → Fin n → ℝ}
    (ha : MatrixRep decode a A) (hq : MatrixRep decode q Q) (hR : MatrixRep decode rr R)
    (j : Fin n) (hg : ∀ i, DotGuards ⟨r.add,r.mul⟩ g (j.val+1)
      (coeff r R j) (row A Q i j)) :
    FunctionRep decode (residual o a q rr j) (residual r A Q R j) := by
  intro i
  exact dot_transfer decode o r g hz hrz hops _ _ _ _ _
    (coeff_transfer decode o r hone hneg hR j) (row_transfer decode ha hq i j) (hg i)

include hz hrz hone hneg hops hsqrt hdiv in
theorem step_transfer {m n : ℕ} {a : Fin m → Fin n → F} {A : Fin m → Fin n → ℝ}
    {s : State F m n} {v : State ℝ m n} (ha : MatrixRep decode a A)
    (hv : StateRep decode s v) (j : Fin n) (hg : Sites r g gs gd A v j) :
    StateRep decode (step o a s j) (step r A v j) := by
  have hR := roff_transfer decode o r g hz hrz hops ha hv.1 hv.2 j hg.1
  have hs := residual_transfer decode o r g hz hrz hone hneg hops ha hv.1 hR j hg.2.1
  have hdot := dot_transfer decode o r g hz hrz hops _ _ _ _ _ hs hs hg.2.2.1
  have hn : decode (norm o (residual o a s.1 (roff o a s.1 s.2 j) j)) =
      some (norm r (residual r A v.1 (roff r A v.1 v.2 j) j)) :=
    hsqrt _ _ hdot hg.2.2.2.1
  constructor
  · intro i
    apply StateUpdates.masked_transfer (rep := fun a x => decode a = some x) (· = j) (hv.1 i)
    intro k _
    exact hdiv _ _ _ _ (hs i) hn (hg.2.2.2.2 i)
  · intro i
    apply StateUpdates.masked_transfer (rep := fun a x => decode a = some x) (· = j) (hv.2 i)
    intro k _
    by_cases hi : i = j
    · simpa [hi] using hn
    · simpa [hi] using hR i k

include hz hrz hone hneg hops hsqrt hdiv in
theorem aux_transfer {m n : ℕ} {a : Fin m → Fin n → F} {A : Fin m → Fin n → ℝ}
    (ha : MatrixRep decode a A) (t : ℕ)
    (hg : ∀ k, k < t → (hk : k < n) → Sites r g gs gd A (aux r A k) ⟨k,hk⟩) :
    StateRep decode (aux o a t) (aux r A t) := by
  induction t with
  | zero => constructor <;> intro i j <;> simpa [aux,hrz] using hz
  | succ t ih =>
    have ht := ih (fun k hk hn => hg k (by omega) hn)
    by_cases hn : t < n
    · simp only [aux,dif_pos hn]
      exact step_transfer decode o r g gs gd hz hrz hone hneg hops hsqrt hdiv ha ht
        ⟨t,hn⟩ (hg t (by omega) hn)
    · simpa only [aux,dif_neg hn] using ht
end Transfer

theorem copied_Q {F : Type} (o : Ops F) {m n : ℕ} (A : Fin m → Fin n → F)
    (s : State F m n) (j k : Fin n) (hk : k ≠ j) (i : Fin m) :
    (step o A s j).1 i k = s.1 i k := by simp [step,StateUpdates.masked,hk]

theorem copied_R {F : Type} (o : Ops F) {m n : ℕ} (A : Fin m → Fin n → F)
    (s : State F m n) (j k : Fin n) (hk : k ≠ j) (i : Fin n) :
    (step o A s j).2 i k = s.2 i k := by simp [step,StateUpdates.masked,hk]

end NumericalAdapters.Algorithms.CGS
