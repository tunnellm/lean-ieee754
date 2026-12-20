import FP.IEEE.Spec.Scaling

/-! Real-value contracts for the two binary logB bindings. -/
namespace FP.IEEE.Spec
open Interchange
noncomputable section

/-- Exponent of the binade containing the magnitude of a finite nonzero input. -/
def IsBinaryExponent (x : ℝ) (e : ℤ) : Prop :=
  (2 : ℝ)^e ≤ |x| ∧ |x| < (2 : ℝ)^(e + 1)

theorem IsBinaryExponent.unique {x : ℝ} {e f : ℤ}
    (he : IsBinaryExponent x e) (hf : IsBinaryExponent x f) : e = f := by
  have le_of_bounds : ∀ {a b : ℤ}, IsBinaryExponent x a → IsBinaryExponent x b → a ≤ b := by
    intro a b ha hb
    by_contra! h
    have hp : (2 : ℝ)^(b + 1) ≤ (2 : ℝ)^a :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact hb.2.not_ge (hp.trans ha.1)
  exact le_antisymm (le_of_bounds he hf) (le_of_bounds hf he)

/-- The associated integer binding reserves the minimum Int32 for exceptions. -/
def LogBInt (I : Interchange) (a : I.Word) (r : Result Int32) : Prop :=
  match I.decode? a with
  | some x => if x = 0 then r = ⟨Int32.minValue, Flags.singleton .invalid⟩
              else IsBinaryExponent x r.value.toInt ∧ r.flags = Flags.empty
  | none => r = ⟨Int32.minValue, Flags.singleton .invalid⟩

/-- Same-format floating logB, with signed infinities for the exceptional
numeric inputs and the binding's NaN policy. -/
def LogBFloat (I : Interchange) (a : I.Word) (r : Result I.Word) : Prop :=
  let d := Datum.decode I a
  if d.isNaN then
    ConvertedNaN I I d r.value ∧ r.flags .invalid = d.isSignaling ∧
      ∀ e, e ≠ .invalid → r.flags e = false
  else if d.isInfinite then r = Result.pure (Datum.infinity false).encode
  else if d.isZero then
    r = ⟨(Datum.infinity true).encode, Flags.singleton .divideByZero⟩
  else ∃ e : ℤ, IsBinaryExponent (I.value a) e ∧ I.decode? r.value = some (e : ℝ) ∧
    I.negative r.value = decide (e < 0) ∧ r.flags = Flags.empty

end
end FP.IEEE.Spec
