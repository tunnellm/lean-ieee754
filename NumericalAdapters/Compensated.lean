import NumericalAdapters.Correction
import NumericalAdapters.Error.Mixed
import NumericalAdapters.Schedule
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Ordered add/sub blocks and correction defects. The representation and visited
guards are independent of local exact, relative or mixed error suppliers.
These blocks do not certify flags, input ordering, representability or termination. -/
noncomputable section
namespace NumericalAdapters.Compensated
open scoped Classical
open FP.Adapters

inductive Op where
  | add | sub
  deriving DecidableEq

/-- A named assignment reads both operands before overwriting its result. -/
structure Assignment where
  op : Op
  result : ℕ
  left : ℕ
  right : ℕ

def assignment {α : Type*} (run : Op → α → α → α)
    (state : ℕ → α) (i : Assignment) : ℕ → α :=
  Function.update state i.result (run i.op (state i.left) (state i.right))

def execute {α : Type*} (run : Op → α → α → α)
    (state : ℕ → α) (block : List Assignment) : ℕ → α :=
  block.foldl (assignment run) state

def Registers {α : Type*} (decode : α → Option ℝ) (state : ℕ → α)
    (values : ℕ → ℝ) : Prop := ∀ k, decode (state k) = some (values k)

def Guards (model : Op → ℝ → ℝ → ℝ) (guard : Op → ℝ → ℝ → Prop)
    (state : ℕ → ℝ) (block : List Assignment) : Prop :=
  FoldGuards (assignment model)
    (fun r i => guard i.op (r i.left) (r i.right)) state block

/-- All finite decoding obligations belong to the supplied operation provider. -/
theorem assignment_transfer {α : Type*} {decode : α → Option ℝ}
    {run : Op → α → α → α} {model : Op → ℝ → ℝ → ℝ}
    {guard : Op → ℝ → ℝ → Prop}
    (hr : ∀ op a b x y, decode a = some x → decode b = some y →
      guard op x y → decode (run op a b) = some (model op x y))
    {a : ℕ → α} {s : ℕ → ℝ} (ha : Registers decode a s)
    {i : Assignment} (hg : guard i.op (s i.left) (s i.right)) :
    Registers decode (assignment run a i) (assignment model s i) := by
  intro k
  by_cases hk : k = i.result
  · subst k
    simpa [assignment] using hr i.op _ _ _ _ (ha i.left) (ha i.right) hg
  · simpa [assignment, Function.update_of_ne hk] using ha k

theorem block_transfer {α : Type*} {decode : α → Option ℝ}
    {run : Op → α → α → α} {model : Op → ℝ → ℝ → ℝ}
    {guard : Op → ℝ → ℝ → Prop}
    (hr : ∀ op a b x y, decode a = some x → decode b = some y →
      guard op x y → decode (run op a b) = some (model op x y))
    {a : ℕ → α} {s : ℕ → ℝ} (ha : Registers decode a s)
    (block : List Assignment) (hg : Guards model guard s block) :
    Registers decode (execute run a block) (execute model s block) := by
  have hi : ∀ xs : List Assignment, List.Forall₂ (fun i j => i = j) xs xs := by
    intro xs
    induction xs with
    | nil => exact .nil
    | cons i xs ih => exact .cons rfl ih
  exact foldl_transfer (rep := Registers decode) (inputRep := fun i j => i = j)
    (guard := fun (s : ℕ → ℝ) (i : Assignment) => guard i.op (s i.left) (s i.right))
    (fun _ _ i j ha hij hg => by subst j; exact assignment_transfer hr ha hg) (hi block) ha hg

/-- Seed the persistent pair and incoming value. Unused registers also hold
the incoming value; no extra arithmetic or zero initialization is inserted. -/
def seed {α : Type*} (s c x : α) : ℕ → α :=
  fun k => if k = 0 then s else if k = 1 then c else x

def PairRep {α : Type*} (decode : α → Option ℝ) (a : α × α) (s : ℝ × ℝ) : Prop :=
  decode a.1 = some s.1 ∧ decode a.2 = some s.2

def pairStep {α : Type*} (run : Op → α → α → α)
    (block : List Assignment) (high low : ℕ) (s : α × α) (x : α) : α × α :=
  let r := execute run (seed s.1 s.2 x) block
  (r high, r low)

def PairGuard (model : Op → ℝ → ℝ → ℝ) (guard : Op → ℝ → ℝ → Prop)
    (block : List Assignment) (s : ℝ × ℝ) (x : ℝ) : Prop :=
  Guards model guard (seed s.1 s.2 x) block

theorem pair_step_transfer {α : Type*} {decode : α → Option ℝ}
    {run : Op → α → α → α} {model : Op → ℝ → ℝ → ℝ}
    {guard : Op → ℝ → ℝ → Prop}
    (hr : ∀ op a b x y, decode a = some x → decode b = some y →
      guard op x y → decode (run op a b) = some (model op x y))
    {a : α × α} {s : ℝ × ℝ} (ha : PairRep decode a s)
    {v : α} {x : ℝ} (hv : decode v = some x)
    (block : List Assignment) (high low : ℕ) (hg : PairGuard model guard block s x) :
    PairRep decode (pairStep run block high low a v) (pairStep model block high low s x) := by
  have hi : Registers decode (seed a.1 a.2 v) (seed s.1 s.2 x) := by
    intro k
    by_cases h0 : k = 0
    · simp [seed, h0, ha.1]
    · by_cases h1 : k = 1
      · simp [seed, h1, ha.2]
      · simp [seed, h0, h1, hv]
  have h := block_transfer hr hi block hg
  exact ⟨h high, h low⟩

theorem pair_fold_transfer {α : Type*} {decode : α → Option ℝ}
    {run : Op → α → α → α} {model : Op → ℝ → ℝ → ℝ}
    {guard : Op → ℝ → ℝ → Prop}
    (hr : ∀ op a b x y, decode a = some x → decode b = some y →
      guard op x y → decode (run op a b) = some (model op x y))
    {a : α × α} {s : ℝ × ℝ} (ha : PairRep decode a s)
    {vs : List α} {xs : List ℝ} (hv : List.Forall₂ (fun v x => decode v = some x) vs xs)
    (block : List Assignment) (high low : ℕ)
    (hg : FoldGuards (pairStep model block high low) (PairGuard model guard block) s xs) :
    PairRep decode (vs.foldl (pairStep run block high low) a)
      (xs.foldl (pairStep model block high low) s) :=
  foldl_transfer (rep := PairRep decode) (inputRep := fun v x => decode v = some x)
    (guard := PairGuard model guard block)
    (fun _ _ _ _ ha hv hg => pair_step_transfer hr ha hv block high low hg) hv ha hg

def model (add sub : ℝ → ℝ → ℝ) : Op → ℝ → ℝ → ℝ
  | .add => add
  | .sub => sub

/-- Registers 0,1 contain a,b; 2,3,4 retain s,a-s,e. -/
def correction : List Assignment :=
  [⟨.add, 2, 0, 1⟩, ⟨.sub, 3, 0, 2⟩, ⟨.add, 4, 3, 1⟩]

/-- Priest's subtraction/subtraction variant retains s,s-a,e. -/
def differenceCorrection : List Assignment :=
  [⟨.add, 2, 0, 1⟩, ⟨.sub, 3, 2, 0⟩, ⟨.sub, 4, 1, 3⟩]

/-- Registers 0,1,2 contain s,e,x; 3,4,5,6 retain y,s',s-s',e'. -/
def kahan : List Assignment :=
  [⟨.add, 3, 2, 1⟩, ⟨.add, 4, 0, 3⟩, ⟨.sub, 5, 0, 4⟩, ⟨.add, 6, 5, 3⟩]

/-- The supplied comparison selects the correction orientation. No commutation
or exactness of rounded operations is assumed by this block. -/
def adaptive (first : Bool) : List Assignment :=
  [⟨.add, 2, 0, 1⟩, ⟨.sub, 3, if first then 0 else 1, 2⟩,
    ⟨.add, 4, 3, if first then 1 else 0⟩]

/-- The literal finite Neumaier source evaluates a separate correction trace.
Retain its extra leading addition, including on the first branch. -/
def adaptiveFinite (first : Bool) : List Assignment :=
  [⟨.add, 2, 0, 1⟩,
    ⟨.add, 3, if first then 0 else 1, if first then 1 else 0⟩,
    ⟨.sub, 4, if first then 0 else 1, 3⟩,
    ⟨.add, 5, 4, if first then 1 else 0⟩]

/-- Alternative summation uses correction's s,e outputs; it does not feed e
into the next input. Its second pass must preserve its own summation schedule. -/
abbrev alternative := correction

/-- Registers 0,1,2 contain s,c,x; 3,5,6,8,9,10,12 retain y,u,t,v,z,s',c'. -/
def priest : List Assignment :=
  [⟨.add, 3, 1, 2⟩, ⟨.sub, 4, 3, 1⟩, ⟨.sub, 5, 2, 4⟩,
    ⟨.add, 6, 3, 0⟩, ⟨.sub, 7, 6, 0⟩, ⟨.sub, 8, 3, 7⟩,
    ⟨.add, 9, 5, 8⟩, ⟨.add, 10, 6, 9⟩,
    ⟨.sub, 11, 10, 6⟩, ⟨.sub, 12, 9, 11⟩]

theorem correction_fields (add sub : ℝ → ℝ → ℝ) (s : ℕ → ℝ) :
    let r := execute (model add sub) s correction
    let t := ExactOperations.correction add sub (s 0) (s 1)
    r 2 = t.high ∧ r 3 = t.difference ∧ r 4 = t.low := by
  simp [execute, correction, assignment, model, ExactOperations.correction]

theorem correction_defect {a b high difference low Bs Bl : ℝ}
    (hs : |difference - (a - high)| ≤ Bs)
    (hl : |low - (difference + b)| ≤ Bl) :
    |high + low - (a + b)| ≤ Bs + Bl := by
  have hid : high + low - (a + b) =
      (difference - (a - high)) + (low - (difference + b)) := by ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add hs hl)

theorem difference_defect {a b high difference low Bs Bl : ℝ}
    (hs : |difference - (high - a)| ≤ Bs)
    (hl : |low - (b - difference)| ≤ Bl) :
    |high + low - (a + b)| ≤ Bs + Bl := by
  have hid : high + low - (a + b) =
      (low - (b - difference)) - (difference - (high - a)) := by ring
  rw [hid]
  have hb := abs_add_le (low - (b - difference)) (-(difference - (high - a)))
  rw [← sub_eq_add_neg, abs_neg] at hb
  exact hb.trans (by linarith)

/-- Exactness is the zero-defect profile; positive additive budgets remain. -/
theorem exact_of_zero_defect {a b high low : ℝ}
    (h : |high + low - (a + b)| ≤ 0) : high + low = a + b :=
  sub_eq_zero.mp (abs_nonpos_iff.mp h)

theorem correction_mixed {add sub : ℝ → ℝ → ℝ} {a b u eta : ℝ}
    (hs : Error.MixedError u eta (a - add a b) (sub a (add a b)))
    (hl : Error.MixedError u eta (sub a (add a b) + b)
      (add (sub a (add a b)) b)) :
    let t := ExactOperations.correction add sub a b
    |t.high + t.low - (a + b)| ≤
      u * |a - t.high| + eta + (u * |t.difference + b| + eta) :=
  correction_defect hs hl

theorem difference_mixed {sub : ℝ → ℝ → ℝ} {a b high u eta : ℝ}
    (hs : Error.MixedError u eta (high - a) (sub high a))
    (hl : Error.MixedError u eta (b - sub high a) (sub b (sub high a))) :
    |high + sub b (sub high a) - (a + b)| ≤
      u * |high - a| + eta + (u * |b - sub high a| + eta) :=
  difference_defect hs hl

theorem kahan_defect {sum correction x y high low By Bc : ℝ}
    (hy : |y - (x + correction)| ≤ By)
    (hc : |high + low - (sum + y)| ≤ Bc) :
    |high + low - (sum + correction + x)| ≤ By + Bc := by
  have hid : high + low - (sum + correction + x) =
      (y - (x + correction)) + (high + low - (sum + y)) := by ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add hy hc)

/-- Covers a separately accumulated correction as well as pair replacement. -/
theorem accumulated_correction_defect {sum c x high low c' Bpair Badd : ℝ}
    (hp : |high + low - (sum + x)| ≤ Bpair)
    (hc : |c' - (c + low)| ≤ Badd) :
    |high + c' - (sum + c + x)| ≤ Bpair + Badd := by
  have hid : high + c' - (sum + c + x) =
      (high + low - (sum + x)) + (c' - (c + low)) := by ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add hp hc)

theorem priest_defect {sum c x y u t v z sum' c' B1 B2 B3 B4 : ℝ}
    (h1 : |y + u - (c + x)| ≤ B1)
    (h2 : |t + v - (sum + y)| ≤ B2)
    (h3 : |z - (u + v)| ≤ B3)
    (h4 : |sum' + c' - (t + z)| ≤ B4) :
    |sum' + c' - (sum + c + x)| ≤ B1 + B2 + B3 + B4 := by
  have hid : sum' + c' - (sum + c + x) =
      (y + u - (c + x)) + (t + v - (sum + y)) +
      (z - (u + v)) + (sum' + c' - (t + z)) := by ring
  rw [hid]
  exact ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4))

/-- Signed defects telescope through any supplied state update and potential. -/
def defectSum {σ : Type*} (step : σ → ℝ → σ) (total : σ → ℝ) :
    σ → List ℝ → ℝ
  | _, [] => 0
  | s, x :: xs => (total (step s x) - (total s + x)) + defectSum step total (step s x) xs

theorem fold_defect_identity {σ : Type*} (step : σ → ℝ → σ) (total : σ → ℝ)
    (s : σ) (xs : List ℝ) :
    total (xs.foldl step s) = total s + xs.sum + defectSum step total s xs := by
  induction xs generalizing s with
  | nil => simp [defectSum]
  | cons x xs ih =>
      simp only [List.foldl_cons, List.sum_cons, defectSum]
      rw [ih]
      ring

def defectBudget {σ : Type*} (step : σ → ℝ → σ) (budget : σ → ℝ → ℝ) :
    σ → List ℝ → ℝ
  | _, [] => 0
  | s, x :: xs => budget s x + defectBudget step budget (step s x) xs

theorem defect_sum_bound {σ : Type*} {step : σ → ℝ → σ}
    {total : σ → ℝ} {budget : σ → ℝ → ℝ} {guard : σ → ℝ → Prop}
    (he : ∀ s x, guard s x → |total (step s x) - (total s + x)| ≤ budget s x)
    (s : σ) (xs : List ℝ) (hg : FoldGuards step guard s xs) :
    |defectSum step total s xs| ≤ defectBudget step budget s xs := by
  induction xs generalizing s with
  | nil => simp [defectSum, defectBudget]
  | cons x xs ih =>
      exact (abs_add_le _ _).trans
        (add_le_add (he s x hg.1) (ih (step s x) hg.2))

theorem fold_error_bound {σ : Type*} {step : σ → ℝ → σ}
    {total : σ → ℝ} {budget : σ → ℝ → ℝ} {guard : σ → ℝ → Prop}
    (he : ∀ s x, guard s x → |total (step s x) - (total s + x)| ≤ budget s x)
    (s : σ) (xs : List ℝ) (hg : FoldGuards step guard s xs) :
    |total (xs.foldl step s) - (total s + xs.sum)| ≤ defectBudget step budget s xs := by
  rw [fold_defect_identity step total s xs]
  simpa only [add_sub_cancel_left] using defect_sum_bound he s xs hg

/-- A distillation transformation remains a supplied update. Exact preservation
is enough for this invariant; it says nothing about finding or reaching termination. -/
theorem recurrence_preserves {σ : Type*} {step : ℕ → σ → σ}
    {total : σ → ℝ} {guard : ℕ → σ → Prop}
    (he : ∀ k s, guard k s → total (step k s) = total s)
    (s : σ) (n : ℕ)
    (hg : ∀ k, k < n → guard k (Schedule.recurrence step s k)) :
    total (Schedule.recurrence step s n) = total s := by
  induction n with
  | zero => rfl
  | succ n ih =>
      exact (he n _ (hg n (Nat.lt_succ_self n))).trans
        (ih (fun k hk => hg k (Nat.lt_trans hk (Nat.lt_succ_self n))))

end NumericalAdapters.Compensated
