import NumericalAdapterCore

/-! A single-rounding affine recurrence with a proved invariant and bounded error. -/
noncomputable section
namespace PortableAffine
open NumericalAdapters NumericalAdapters.Error NumericalAdapters.Profiles
open NumericalAdapters.Normality NumericalAdapters.RangeInvariants NumericalAdapters.Schedule

def exactStep (s : ℝ) : ℝ := s/2+2
def Invariant (s : ℝ) : Prop := 1 ≤ s ∧ s ≤ 6

theorem preserve {u eta : ℝ} {round : ℕ → ℝ → ℝ}
    (hu : 0 ≤ u) (hcap : u ≤ 1/10) (he : 0 ≤ eta) (hecap : eta ≤ 1/10)
    (herror : ∀ k x, RoundingInput 1 20 x → MixedError u eta x (round k x))
    (k : ℕ) {s : ℝ} (hs : Invariant s) :
    RoundingInput 1 20 (exactStep s) ∧
      (round k (exactStep s) = 0 ∨ 1 ≤ |round k (exactStep s)|) ∧
      Invariant (round k (exactStep s)) := by
  have guard : RoundingInput 1 20 (exactStep s) := by
    right
    rw [abs_of_pos (show 0 < exactStep s by dsimp [exactStep];linarith [hs.1])]
    constructor <;> dsimp [exactStep] <;> linarith [hs.1,hs.2]
  obtain ⟨hg,hl,hh⟩ := affine_preserve (m := 1) (threshold := 20) (s := s)
    (round := round k) (by norm_num) (by norm_num) hu hcap he hecap
    (by simpa only [Invariant,mul_one] using hs)
    (by simpa only [exactStep,mul_one] using herror k _ guard)
  have hl' : 1 ≤ round k (exactStep s) := by simpa only [exactStep,mul_one] using hl
  have hh' : round k (exactStep s) ≤ 6 := by simpa only [exactStep,mul_one] using hh
  exact ⟨by simpa only [exactStep,mul_one] using hg,
    Or.inr (by rw [abs_of_nonneg (by linarith)];exact hl'), hl', hh'⟩

theorem invariants {u eta : ℝ} {round : ℕ → ℝ → ℝ}
    (hu : 0 ≤ u) (hcap : u ≤ 1/10) (he : 0 ≤ eta) (hecap : eta ≤ 1/10)
    (herror : ∀ k x, RoundingInput 1 20 x → MixedError u eta x (round k x))
    {s : ℝ} (hs : Invariant s) :
    ∀ n, Invariant (recurrence (fun k s => round k (exactStep s)) s n) := by
  intro n
  induction n with
  | zero => exact hs
  | succ n ih => exact (preserve hu hcap he hecap herror n ih).2.2

theorem error_bound {u eta : ℝ} {round : ℕ → ℝ → ℝ}
    (hu : 0 ≤ u) (hcap : u ≤ 1/10) (he : 0 ≤ eta) (hecap : eta ≤ 1/10)
    (herror : ∀ k x, RoundingInput 1 20 x → MixedError u eta x (round k x))
    {s : ℝ} (hs : Invariant s) (n : ℕ) :
    |recurrence (fun k s => round k (exactStep s)) s n -
      recurrence (fun _ s => exactStep s) s n| ≤ 2*(5*u+eta) := by
  have hi := invariants hu hcap he hecap herror hs
  have hbudget : 0 ≤ 5*u+eta := by positivity
  induction n with
  | zero => simpa [recurrence] using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hbudget)
  | succ n ih =>
    let r := recurrence (fun k s => round k (exactStep s)) s n
    let v := recurrence (fun _ s => exactStep s) s n
    have hs' := hi n
    have hg := (preserve hu hcap he hecap herror n hs').1
    have localError := herror n (exactStep r) hg
    have hz : 0 ≤ exactStep r := by dsimp [exactStep];linarith [hs'.1]
    have hmax : exactStep r ≤ 5 := by dsimp [exactStep];linarith [hs'.2]
    have hb : u*|exactStep r|+eta ≤ 5*u+eta := by
      rw [abs_of_nonneg hz]
      simpa only [mul_comm] using add_le_add (mul_le_mul_of_nonneg_left hmax hu) (le_refl eta)
    have identity : exactStep r-exactStep v = (r-v)/2 := by dsimp [exactStep];ring
    change |round n (exactStep r)-exactStep v| ≤ _
    calc
      _ ≤ |round n (exactStep r)-exactStep r|+|exactStep r-exactStep v| := by
        have h := abs_add_le (round n (exactStep r)-exactStep r) (exactStep r-exactStep v)
        simpa only [sub_add_sub_cancel] using h
      _ ≤ (5*u+eta)+|r-v|/2 := by
        rw [identity,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact add_le_add (localError.trans hb) le_rfl
      _ ≤ _ := by dsimp [r,v] at *;linarith [ih]

theorem mixed_execution {α : Type*} (decode : α → Option ℝ)
    (run : ℕ → α → α) (round : ℕ → ℝ → ℝ)
    {u eta : ℝ} (hu : 0 ≤ u) (hcap : u ≤ 1/10) (he : 0 ≤ eta) (hecap : eta ≤ 1/10)
    (herror : ∀ k x, RoundingInput 1 20 x → MixedError u eta x (round k x))
    (hr : ∀ k a s, decode a = some s → RoundingInput 1 20 (exactStep s) →
      decode (run k a) = some (round k (exactStep s)))
    {initial : α} {s : ℝ} (hd : decode initial = some s) (hs : Invariant s) (n : ℕ) :
    decode (recurrence run initial n) =
        some (recurrence (fun k s => round k (exactStep s)) s n) ∧
    |recurrence (fun k s => round k (exactStep s)) s n -
      recurrence (fun _ s => exactStep s) s n| ≤ 2*(5*u+eta) ∧
    Invariant (recurrence (fun k s => round k (exactStep s)) s n) ∧
    (∀ k, k < n →
      RoundingInput 1 20 (exactStep (recurrence (fun k s => round k (exactStep s)) s k)) ∧
      NormalStorage 1 decode (run k (recurrence run initial k))) := by
  obtain ⟨hout,hp,hg⟩ := recurrence_evidence (P := fun _ s => Invariant s) 1 20 n hd hs
    (fun k s hk hp => preserve hu hcap he hecap herror k hp) hr
  exact ⟨hout,error_bound hu hcap he hecap herror hs n,hp,hg⟩

theorem relative_execution {α : Type*} (decode : α → Option ℝ)
    (run : ℕ → α → α) (round : ℕ → ℝ → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hcap : u ≤ 1/10)
    (herror : ∀ k x, RoundingInput 1 20 x → RelativeError u x (round k x))
    (hr : ∀ k a s, decode a = some s → RoundingInput 1 20 (exactStep s) →
      decode (run k a) = some (round k (exactStep s)))
    {initial : α} {s : ℝ} (hd : decode initial = some s) (hs : Invariant s) (n : ℕ) :
    decode (recurrence run initial n) =
        some (recurrence (fun k s => round k (exactStep s)) s n) ∧
    |recurrence (fun k s => round k (exactStep s)) s n -
      recurrence (fun _ s => exactStep s) s n| ≤ 10*u ∧
    Invariant (recurrence (fun k s => round k (exactStep s)) s n) ∧
    (∀ k, k < n →
      RoundingInput 1 20 (exactStep (recurrence (fun k s => round k (exactStep s)) s k)) ∧
      NormalStorage 1 decode (run k (recurrence run initial k))) := by
  have h := mixed_execution decode run round hu hcap (by norm_num) (by norm_num)
    (fun k x hx => relative_mixed (herror k x hx) le_rfl) hr hd hs n
  simpa only [add_zero, show (2 : ℝ)*(5*u) = 10*u by ring] using h

end PortableAffine

/-- info: 'PortableAffine.preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableAffine.preserve

/-- info: 'PortableAffine.invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableAffine.invariants

/-- info: 'PortableAffine.error_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableAffine.error_bound

/-- info: 'PortableAffine.mixed_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableAffine.mixed_execution

/-- info: 'PortableAffine.relative_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableAffine.relative_execution
