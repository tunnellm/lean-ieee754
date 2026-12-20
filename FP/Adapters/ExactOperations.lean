import NumericalAdapters.Correction
import FP.Adapters.Addition
import FP.Adapters.Subtraction

/-! Exactness from representability, separated from the nearest selector and
execution. These contracts admit gradual underflow. Scaling carries a per-site
closure hypothesis; no bounded format is closed under arbitrary powers of two. -/
noncomputable section
namespace FP.Adapters.ExactOperations
open NumericalAdapters

def SubtractionClosure (S : ℝ → Prop) (relation : ℝ → ℝ → Prop) : Prop :=
  ∀ x y, S x → S y → relation x y → S (x - y)

def SameSignSterbenz (x y : ℝ) : Prop :=
  0 ≤ x * y ∧ |x| / 2 ≤ |y| ∧ |y| ≤ 2 * |x|

theorem subtraction {S : ℝ → Prop} {relation : ℝ → ℝ → Prop}
    {sub : ℝ → ℝ → ℝ}
    (hc : SubtractionClosure S relation)
    (hn : ∀ x y, S x → S y → relation x y → Nearest S (x - y) (sub x y)) :
    ExactProfile Subtraction.exact (fun i => sub i.1 i.2)
      (fun i => S i.1 ∧ S i.2 ∧ relation i.1 i.2) :=
  ⟨fun i hi => (hn i.1 i.2 hi.1 hi.2.1 hi.2.2).eq_self
    (hc i.1 i.2 hi.1 hi.2.1 hi.2.2)⟩

theorem abs_mem {S : ℝ → Prop} (hn : ∀ x, S x → S (-x))
    {x : ℝ} (hx : S x) : S |x| := by
  by_cases h : 0 ≤ x
  · simpa [abs_of_nonneg h] using hx
  · simpa [abs_of_neg (lt_of_not_ge h)] using hn x hx

theorem negation {S : ℝ → Prop} {rounded : ℝ → ℝ}
    (hc : ∀ x, S x → S (-x)) (hn : ∀ x, S x → Nearest S (-x) (rounded x)) :
    ExactProfile (fun x => -x) rounded S :=
  ⟨fun x hx => (hn x hx).eq_self (hc x hx)⟩

theorem absolute {S : ℝ → Prop} {rounded : ℝ → ℝ}
    (hc : ∀ x, S x → S (-x)) (hn : ∀ x, S x → Nearest S |x| (rounded x)) :
    ExactProfile (fun x => |x|) rounded S :=
  ⟨fun x hx => (hn x hx).eq_self (abs_mem hc hx)⟩

def scaled (i : ℝ × ℤ) : ℝ := i.1 * (2 : ℝ) ^ i.2

theorem scaling {S : ℝ → Prop} {model : ℝ × ℤ → ℝ}
    {guard : ℝ × ℤ → Prop}
    (hc : ∀ i, guard i → S (scaled i))
    (hn : OperationErrorOn scaled model guard (fun _ x y => Nearest S x y)) :
    ExactProfile scaled model guard :=
  RoundingProfiles.exact_on_mem hn hc

/-- Covers any exact operation, including sign changes, Sterbenz sites and
checked scaling. Decoder evidence is independent of mathematical closure. -/
theorem execution {ι α : Type*} {execute : ι → α} {decode : α → Option ℝ}
    {spec model : ι → ℝ} {guard : ι → Prop}
    (hr : OperationRealizesOn execute decode model guard)
    (he : ExactProfile spec model guard) {i : ι} (hg : guard i) :
    decode (execute i) = some (spec i) := by
  rw [hr.value i hg, he.bound i hg]

theorem correction_exact {add sub : ℝ → ℝ → ℝ} {a b : ℝ}
    (hs : sub a (add a b) = a - add a b)
    (hl : add (a - add a b) b = (a - add a b) + b) :
    (correction add sub a b).exact a b := by
  dsimp [correction, CorrectionTrace.exact]
  rw [hs, hl]
  ring

theorem correction_exact_of_grid {S : ℝ → Prop}
    {add sub : ℝ → ℝ → ℝ} {a b : ℝ}
    (hs : sub a (add a b) = a - add a b)
    (hn : Nearest S ((a - add a b) + b) (add (a - add a b) b))
    (hl : S ((a - add a b) + b)) :
    (correction add sub a b).exact a b :=
  correction_exact hs (hn.eq_self hl)

/-- Transfer the high and low fields once the original schedule has been
realized. No claim is made about a different error-free transform. -/
theorem correction_execution {α : Type*} {decode : α → Option ℝ}
    {high low : α} {t : CorrectionTrace} {a b : ℝ}
    (hh : decode high = some t.high) (hl : decode low = some t.low)
    (he : t.exact a b) :
    ∃ s e, decode high = some s ∧ decode low = some e ∧ s + e = a + b :=
  ⟨t.high, t.low, hh, hl, he⟩

end FP.Adapters.ExactOperations
