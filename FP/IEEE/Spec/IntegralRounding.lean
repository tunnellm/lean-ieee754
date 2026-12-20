import FP.IEEE.Spec.Arithmetic
import FP.IEEE.Spec.IntegerRoundingCharacterization

/-! Same-format integral rounding under default exception handling. -/
namespace FP.IEEE.Spec
open Interchange
noncomputable section

/-- Integer selection preserves representability in a binary format whose
largest least-significant-bit exponent reaches zero. -/
theorem roundInteger_representable (F : Format) (h0 : (F.fractionBits : ℤ) ≤ F.emax)
    (mode : RoundingMode) {x : ℝ} (hx : F.Representable x) :
    F.Representable (roundInteger mode x : ℝ) := by
  obtain ⟨m, e, hel, heu, hm, hval⟩ := hx
  by_cases he : 0 ≤ e
  · let k : ℤ := m * (2 : ℤ) ^ e.toNat
    have hk : x = (k : ℝ) := by
      dsimp [k]
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg he]
      exact hval
    rw [hk, roundInteger_intCast, ← hk]
    exact ⟨m, e, hel, heu, hm, hval⟩
  · have hp : (0 : ℝ) < 2 ^ F.fractionBits := by positivity
    have hs : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hb : |x| < (2 : ℝ) ^ F.fractionBits := by
      rw [hval, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
      calc
        _ ≤ |(m : ℝ)| * (2 : ℝ) ^ (-1 : ℤ) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
        _ < (2 : ℝ) ^ F.precision * (2 : ℝ) ^ (-1 : ℤ) :=
          mul_lt_mul_of_pos_right hm (by positivity)
        _ = _ := by simp [Format.precision, pow_succ]
    have hn := roundInteger_abs_le mode x (2 ^ F.fractionBits) (by exact_mod_cast hb)
    have hn' : |(roundInteger mode x : ℝ)| ≤ (2 : ℝ) ^ F.fractionBits := by exact_mod_cast hn
    refine ⟨roundInteger mode x, 0, by omega, by omega, ?_, by simp⟩
    exact hn'.trans_lt (by rw [Format.precision, pow_succ]; linarith)

/-- The destination decodes to the selected integer. A zero result takes the
operand sign, and an already integral operand retains its encoding. -/
def FiniteIntegralRounding (I : Interchange) (reportInexact : Bool) (mode : RoundingMode)
    (a : I.Word) (r : Result I.Word) : Prop :=
  let x := I.value a
  let n := (roundInteger mode x : ℝ)
  I.decode? r.value = some n ∧
    I.negative r.value = realSign n (I.negative a) ∧
    (n = x → r.value = a) ∧
    (r.flags .inexact = true ↔ reportInexact = true ∧ n ≠ x) ∧
    ∀ e, e ≠ .inexact → r.flags e = false

/-- Total contract for every stored operand and all five local flags. -/
def IntegralRounding (I : Interchange) (reportInexact : Bool) (mode : RoundingMode)
    (a : I.Word) (r : Result I.Word) : Prop :=
  let d := Datum.decode I a
  if d.isNaN then NaNResult I [d] r
  else if d.isInfinite then r.value = a ∧ r.flags = Flags.empty
  else FiniteIntegralRounding I reportInexact mode a r

end
end FP.IEEE.Spec
