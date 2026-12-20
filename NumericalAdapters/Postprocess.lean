import NumericalAdapters.Providers

/-! A guarded postprocessor consumes the stored result of the first stage.
The error analysis compares the exact postprocessor at the computed and exact
intermediates, using a gain for that pair of values. -/

namespace NumericalAdapters.Postprocess

open Providers Profiles Error

variable {A S F G : Type*} {rep : S → A → Prop}
  {decode : F → Option ℝ} {outDecode : G → Option ℝ}

/-- Compose the specified rounded models and feed the first stored output
directly to the second stage. The second guard sees the computed intermediate. -/
def compose (first : Binding rep decode) (next : Binding (ScalarRep decode) outDecode) :
    Binding rep outDecode where
  model := next.model ∘ first.model
  guard := fun x => first.guard x ∧ next.guard (first.model x)
  run := next.run ∘ first.run
  realizes := fun s x hs hg =>
    next.realizes (first.run s) (first.model x) (first.realizes s x hs hg.1) hg.2

theorem transfer (first : Binding rep decode) (next : Binding (ScalarRep decode) outDecode)
    {s : S} {x : A} (hs : rep s x) (hg : (compose first next).guard x) :
    outDecode (next.run (first.run s)) = some (next.model (first.model x)) :=
  (compose first next).realizes s x hs hg

/-- A local Lipschitz estimate for the exact postprocessor propagates the
first-stage error. The second-stage budget and floor are evaluated at the
computed intermediate. The bound uses the magnitude of the exact composite. -/
theorem bound (first : Binding rep decode) (next : Binding (ScalarRep decode) outDecode)
    {spec1 : A → ℝ} {spec2 : ℝ → ℝ} {u1 e1 gain : A → ℝ} {u2 e2 : ℝ → ℝ}
    (law1 : MixedProfile spec1 first.model first.guard u1 e1)
    (law2 : MixedProfile spec2 next.model next.guard u2 e2)
    (hu2 : ∀ y, next.guard y → 0 ≤ u2 y)
    (hgain : ∀ x, (compose first next).guard x → 0 ≤ gain x)
    (hlip : ∀ x, (compose first next).guard x →
      |spec2 (first.model x) - spec2 (spec1 x)| ≤ gain x * |first.model x - spec1 x|) :
    OperationErrorOn (spec2 ∘ spec1) (compose first next).model (compose first next).guard
      (fun x z y => |y - z| ≤ (1 + u2 (first.model x)) * gain x * (u1 x * |spec1 x| + e1 x) +
        u2 (first.model x) * |z| + e2 (first.model x)) := by
  constructor
  intro x hx
  rcases hx with ⟨hg1, hg2⟩
  let mid := first.model x
  let z := spec2 (spec1 x)
  let E := u1 x * |spec1 x| + e1 x
  have hshift : |spec2 mid - z| ≤ gain x * E :=
    (hlip x ⟨hg1, hg2⟩).trans
      (mul_le_mul_of_nonneg_left (law1.bound x hg1) (hgain x ⟨hg1, hg2⟩))
  have hmag : |spec2 mid| ≤ gain x * E + |z| := by
    simpa only [sub_add_cancel] using
      (abs_add_le (spec2 mid - z) z).trans (add_le_add hshift le_rfl)
  have hlocal : |next.model mid - spec2 mid| ≤ u2 mid * |spec2 mid| + e2 mid :=
    law2.bound mid hg2
  change |next.model mid - z| ≤ (1 + u2 mid) * gain x * E + u2 mid * |z| + e2 mid
  calc
    |next.model mid - z| ≤ |next.model mid - spec2 mid| + |spec2 mid - z| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (next.model mid - spec2 mid) (spec2 mid - z)
    _ ≤ (u2 mid * |spec2 mid| + e2 mid) + gain x * E := add_le_add hlocal hshift
    _ ≤ (u2 mid * (gain x * E + |z|) + e2 mid) + gain x * E :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hmag (hu2 mid hg2)) le_rfl) le_rfl
    _ = _ := by ring

/-- Affine postprocessing gives another mixed profile. The propagated floor
scales with `|a|`, and the translation contributes `u1 x * |b|` to the floor. -/
theorem affine_mixed (first : Binding rep decode) (next : Binding (ScalarRep decode) outDecode)
    {spec1 : A → ℝ} {u1 e1 : A → ℝ} {u2 e2 : ℝ → ℝ} (a b : ℝ)
    (law1 : MixedProfile spec1 first.model first.guard u1 e1)
    (law2 : MixedProfile (fun y => a * y + b) next.model next.guard u2 e2)
    (hu1 : ∀ x, first.guard x → 0 ≤ u1 x)
    (hu2 : ∀ y, next.guard y → 0 ≤ u2 y) :
    MixedProfile (fun x => a * spec1 x + b) (compose first next).model (compose first next).guard
      (fun x => (1 + u2 (first.model x)) * u1 x + u2 (first.model x))
      (fun x => (1 + u2 (first.model x)) * (|a| * e1 x + u1 x * |b|) + e2 (first.model x)) := by
  have hbound := bound first next (gain := fun _ => |a|) law1 law2 hu2
    (fun _ _ => abs_nonneg a) (fun x _ => by
      rw [show a * first.model x + b - (a * spec1 x + b) = a * (first.model x - spec1 x) by ring,
        abs_mul])
  constructor
  intro x hx
  let v := u2 (first.model x)
  let z := a * spec1 x + b
  have hmag : |a| * |spec1 x| ≤ |z| + |b| := by
    rw [← abs_mul, show a * spec1 x = z + (-b) by dsimp [z]; ring]
    simpa only [abs_neg] using abs_add_le z (-b)
  have hcoeff : 0 ≤ (1 + v) * u1 x :=
    mul_nonneg (add_nonneg zero_le_one (hu2 _ hx.2)) (hu1 x hx.1)
  change |(compose first next).model x - z| ≤
    ((1 + v) * u1 x + v) * |z| + ((1 + v) * (|a| * e1 x + u1 x * |b|) + e2 (first.model x))
  calc
    _ ≤ (1 + v) * |a| * (u1 x * |spec1 x| + e1 x) + v * |z| + e2 (first.model x) :=
      hbound.bound x hx
    _ = ((1 + v) * u1 x) * (|a| * |spec1 x|) +
        ((1 + v) * |a| * e1 x + v * |z| + e2 (first.model x)) := by ring
    _ ≤ ((1 + v) * u1 x) * (|z| + |b|) +
        ((1 + v) * |a| * e1 x + v * |z| + e2 (first.model x)) :=
      add_le_add (mul_le_mul_of_nonneg_left hmag hcoeff) le_rfl
    _ = _ := by ring

end NumericalAdapters.Postprocess
