import NumericalAdapters.Sticky
import NumericalAdapters.NormalityCore

/-! Independent, executable checks on a visited trace. The supplier
records the exact argument to rounding when available. Missing evidence
can prevent a certificate, without implying the event occurred. -/
namespace NumericalAdapters.Safety

inductive Property where
  | finite
  | clear (signal : Signal)
  | noSubnormal
  | noFlush
  deriving DecidableEq

structure Report (ι : Type*) where
  site : ι
  exactInput : Option ℚ
  stored : Option ℚ
  subnormal : Bool
  flags : Option FlagSet

abbrev Trace (ι W : Type*) := SiteComposition.Recorded (Report ι) W

variable {ι A B : Type*}

def checkSite (p : Property) (r : Report ι) : Bool :=
  match p with
  | .finite => r.stored.isSome
  | .clear f => r.flags.any (fun flags => !(flags f))
  | .noSubnormal => !r.subnormal
  | .noFlush =>
    match r.exactInput, r.stored with
    | some x, some y => decide (x = 0 ∨ y ≠ 0)
    | _, _ => false

def Holds (p : Property) (r : Report ι) : Prop :=
  match p with
  | .finite => ∃ y, r.stored = some y
  | .clear f => ∃ flags, r.flags = some flags ∧ flags f = false
  | .noSubnormal => r.subnormal = false
  | .noFlush => ∃ x y, r.exactInput = some x ∧ r.stored = some y ∧
      Normality.NoNonzeroFlush (x : ℝ) (y : ℝ)

theorem site_sound (p : Property) (r : Report ι) (h : checkSite p r = true) : Holds p r := by
  cases p with
  | finite => exact Option.isSome_iff_exists.mp h
  | noSubnormal => simpa [Holds, checkSite] using h
  | clear f =>
    cases hf : r.flags with
    | none => simp [checkSite,hf] at h
    | some flags => exact ⟨flags,hf,by simpa [checkSite,hf] using h⟩
  | noFlush =>
    cases hx : r.exactInput <;> cases hy : r.stored <;> simp [checkSite,hx,hy] at h
    refine ⟨_,_,hx,hy,?_⟩
    simp only [Normality.NoNonzeroFlush, ne_eq, Rat.cast_eq_zero]
    tauto

def check (p : Property) (t : Trace ι A) : Bool := t.sites.all (checkSite p)

theorem sound (p : Property) (t : Trace ι A) (h : check p t = true) :
    ∀ r ∈ t.sites, Holds p r :=
  fun r hr => site_sound p r (List.all_eq_true.mp h r hr)

theorem check_bind (p : Property) (t : Trace ι A) (k : A → Trace ι B) :
    check p (t.andThen k) = (check p t && check p (k t.value)) := by
  simp [check, SiteComposition.Recorded.andThen]

theorem composed (p : Property) (t : Trace ι A) (k : A → Trace ι B)
    (ht : check p t = true) (hk : check p (k t.value) = true) :
    ∀ r ∈ (t.andThen k).sites, Holds p r := by
  exact sound _ _ (by rw [check_bind, ht, hk]; rfl)

end NumericalAdapters.Safety
