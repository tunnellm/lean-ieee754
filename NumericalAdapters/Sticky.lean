import NumericalAdapters.SiteComposition

/-! Ordered exception events. Bind passes the raw stored value forward.
A provider without flag evidence can still expose its value. Its flag report
is unavailable, distinct from a report that no exceptions were raised. -/
namespace NumericalAdapters

inductive Signal where
  | invalid | divideByZero | overflow | underflow | inexact
  deriving DecidableEq, Repr

abbrev FlagSet := Signal → Bool

namespace FlagSet

def clear : FlagSet := fun _ => false
def single (s : Signal) : FlagSet := fun t => decide (t = s)
def union (a b : FlagSet) : FlagSet := fun f => a f || b f

theorem union_assoc (a b c : FlagSet) : union (union a b) c = union a (union b c) := by
  funext f
  simp [union, Bool.or_assoc]

/-- A missing report cannot certify that all five flags are clear. -/
def combine (a b : Option FlagSet) : Option FlagSet :=
  a.bind fun x => b.map (union x)

theorem combine_assoc (a b c : Option FlagSet) :
    combine (combine a b) c = combine a (combine b c) := by
  cases a <;> cases b <;> cases c <;> simp [combine, union_assoc]

end FlagSet

structure FlagEvent (ι : Type*) where
  site : ι
  raised : FlagSet

/-- A log is a capability available only with full flag observations.
Its sites may be repeated and are ordered by execution. -/
abbrev Logged (ι A : Type*) := SiteComposition.Recorded (FlagEvent ι) A

namespace Logged
variable {ι A B C : Type*}

def pure (a : A) : Logged ι A := ⟨a, []⟩
def emit (i : ι) (a : A) (raised : FlagSet) : Logged ι A := ⟨a, [⟨i, raised⟩]⟩

def bind (r : Logged ι A) (k : A → Logged ι B) : Logged ι B := r.andThen k

theorem bind_assoc (r : Logged ι A) (k : A → Logged ι B) (g : B → Logged ι C) :
    bind (bind r k) g = bind r (fun a => bind (k a) g) := by
  simp [bind, SiteComposition.Recorded.andThen, List.append_assoc]

def flags (r : Logged ι A) : FlagSet := fun f => r.sites.any (fun e => e.raised f)

def finish (initial : FlagSet) (r : Logged ι A) : FlagSet :=
  FlagSet.union initial (flags r)

theorem flags_bind (r : Logged ι A) (k : A → Logged ι B) :
    flags (bind r k) = FlagSet.union (flags r) (flags (k r.value)) := by
  funext f
  simp [flags, bind, SiteComposition.Recorded.andThen, FlagSet.union]

theorem finish_bind (initial : FlagSet) (r : Logged ι A) (k : A → Logged ι B) :
    finish initial (bind r k) = finish (finish initial r) (k r.value) := by
  rw [finish, flags_bind, ← FlagSet.union_assoc]
  rfl

theorem finish_iff (initial : FlagSet) (r : Logged ι A) (f : Signal) :
    finish initial r f = true ↔ initial f = true ∨ ∃ e ∈ r.sites, e.raised f = true := by
  simp [finish, FlagSet.union, flags, List.any_eq_true]

theorem no_spurious (initial : FlagSet) (r : Logged ι A) (f : Signal)
    (hi : initial f = false) (h : ∀ e ∈ r.sites, e.raised f = false) :
    finish initial r f = false := by
  apply Bool.eq_false_iff.mpr
  intro hf
  rcases (finish_iff initial r f).mp hf with h0 | ⟨e, he, h1⟩
  · simp [hi] at h0
  · simp [h e he] at h1

/-- A conditional executes exactly the selected continuation. -/
def branch (c : Logged ι Bool) (yes no : Unit → Logged ι A) : Logged ι A :=
  bind c (fun b => if b then yes () else no ())

theorem branch_sites (c : Logged ι Bool) (yes no : Unit → Logged ι A) :
    (branch c yes no).sites = c.sites ++ (if c.value then yes () else no ()).sites := rfl

end Logged
end NumericalAdapters
