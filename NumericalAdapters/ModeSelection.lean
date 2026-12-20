import NumericalAdapters.Modes

/-! Deterministic selector requests. Support is supplied by an implementation
and can differ by operation. A failed lookup never substitutes a nearby mode. -/
namespace NumericalAdapters

inductive Mode where
  | nearestEven | nearestAway | towardZero | towardPositive | towardNegative
  deriving DecidableEq, Repr

def FourMode.promote : FourMode → Mode
  | .nearestEven => .nearestEven
  | .towardZero => .towardZero
  | .towardPositive => .towardPositive
  | .towardNegative => .towardNegative

def Mode.legacy? : Mode → Option FourMode
  | .nearestEven => some .nearestEven
  | .nearestAway => none
  | .towardZero => some .towardZero
  | .towardPositive => some .towardPositive
  | .towardNegative => some .towardNegative

@[simp] theorem FourMode.legacy_promote (m : FourMode) : m.promote.legacy? = some m := by
  cases m <;> rfl

theorem Mode.legacy_iff (m : Mode) (k : FourMode) :
    m.legacy? = some k ↔ k.promote = m := by
  cases m <;> cases k <;> decide

abbrev ModePlan (ι : Type*) := ι → Mode

namespace ModePlan
variable {ι : Type*}

def uniform (mode : Mode) : ModePlan ι := fun _ => mode

def set [DecidableEq ι] (plan : ModePlan ι) (site : ι) (m : Mode) : ModePlan ι :=
  fun i => if i = site then m else plan i

@[simp] theorem at_site [DecidableEq ι] (plan : ModePlan ι) (i : ι) (m : Mode) :
    set plan i m i = m := if_pos rfl

theorem elsewhere [DecidableEq ι] (plan : ModePlan ι) {i j : ι} (h : j ≠ i) (m : Mode) :
    set plan i m j = plan j := if_neg h

end ModePlan

/-- The type of the supplied proof or implementation can depend on the
requested selector. This prevents evidence for one mode being reused as
evidence for another without an explicit transfer. -/
structure ModeProvider (P : Mode → Type*) where
  supports : Mode → Prop
  available : ∀ m, Decidable (supports m)
  supply : ∀ m, supports m → P m

namespace ModeProvider
variable {P : Mode → Type*}

def lookup (p : ModeProvider P) (m : Mode) : Option (P m) :=
  @dite _ (p.supports m) (p.available m) (fun h => some (p.supply m h)) (fun _ => none)

theorem lookup_supported (p : ModeProvider P) (m : Mode) (h : p.supports m) :
    p.lookup m = some (p.supply m h) := by
  unfold lookup
  exact dif_pos h

theorem lookup_none (p : ModeProvider P) (m : Mode) :
    p.lookup m = none ↔ ¬p.supports m := by
  by_cases h : p.supports m
  · simp [lookup_supported p m h, h]
  · simp [lookup, h]

def total (f : ∀ m, P m) : ModeProvider P :=
  ⟨fun _ => True, fun _ => isTrue trivial, fun m _ => f m⟩

def select {ι : Type*} (p : ModeProvider P) (plan : ModePlan ι)
    (h : ∀ i, p.supports (plan i)) (i : ι) : P (plan i) :=
  p.supply (plan i) (h i)

theorem select_uniform {ι : Type*} (p : ModeProvider P) (m : Mode)
    (h : p.supports m) (i : ι) :
    p.select (ModePlan.uniform m) (fun _ => h) i = p.supply m h := rfl

end ModeProvider
end NumericalAdapters
