import FloatLibNumericalAdapter.Reported

/-! Explicit NaN selection, payload policy and signed zero evidence. -/
namespace NumericalAdapters.FloatLibBackend.Rich
open FloatLib.Floats.Formats.BinaryInterchange Model
variable {F D : FloatFormat}

def retained (D : FloatFormat) (p : ℕ) :=
  if p < 2 ^ (D.fracWidth - 1) then p else 0

theorem propagated (h : D.encoding = .ieee) (s : Bool) (p : ℕ) :
    read (propagatedNaN D s p) = .nan s false (retained D p) := by
  let q := 2 ^ (D.fracWidth - 1)
  have hp : retained D p < q := by unfold retained q; split <;> first | assumption | positivity
  have hw := D.fracWidth_pos
  have hd : 2 ^ D.fracWidth = 2 * q := by
    unfold q
    rw [← Nat.pow_succ']; congr 1; omega
  have hn := isNaN_propagatedNaN D s p (by simp [h])
  let x := propagatedNaN D s p
  have hx : x = ofFields D s D.expAllOnesNat (q + retained D p) := by
    simp [x, propagatedNaN, h, q, retained]
  have hf : fracField x = q + retained D p := by
    rw [hx, fracField_ofFields_of_lt _ _ _ _ (by omega)]
  have hs : signBit x = s := by rw [hx, signBit_ofFields]
  have hq : isSNaN x = false := by
    have hg : 0 < q := by unfold q; positivity
    have he : (q + retained D p) / q = 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ hg, Nat.div_eq_of_lt hp]
    simp only [isSNaN, h, Model.IEEE.isSNaN, and_quietBit_eq_zero_iff, hf,
      Nat.testBit_eq_decide_div_mod_eq]
    unfold q at he ⊢
    rw [he]
    simp
  have hl : Nat.log2 (q + retained D p) = D.fracWidth - 1 := by
    rw [Nat.log2_eq_iff (by omega), show D.fracWidth - 1 + 1 = D.fracWidth by omega]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  change read x = _
  change isNaN x = true at hn
  simp [read, hn, isFinite_eq_false_of_isNaN hn, hs, hq, nanPayload,
    payloadOfNaNField, h, hf, hl, q]

theorem cast_nan (h : D.encoding = .ieee) (x : Model F) (hn : isNaN x)
    (m : FourMode) :
    let r := (convert F D).run m x
    read r.1 = .nan (signBit x) false (retained D (nanPayload x)) ∧
    r.2 = fun e => (e == .invalid) && isSNaN x := by
  change read (castWithStatus F D x (direction m)).value = _ ∧
    report (castWithStatus F D x (direction m)).status = _
  rw [castWithStatus_value, castWithRounding_of_isNaN _ _ hn, propagated h]
  have hp := isNaN_propagatedNaN D (signBit x) (nanPayload x) (by simp [h])
  refine ⟨rfl, ?_⟩
  funext e
  simp only [castWithStatus, hn, dite_true, castWithRounding_of_isNaN _ _ hn, hp]
  cases e <;> cases hs : isSNaN x <;> rfl

theorem signed_zero (x : Model F) (hz : isZero x = true) : read x = .zero (signBit x) := by
  simp [read, isFinite_eq_true_of_isZero_eq_true x hz, hz]

theorem quiet_selected (h : F.encoding = .ieee) (x : Model F) (hn : isNaN x) :
    read (quietNaN x) = .nan (signBit x) false (retained F (nanPayload x)) := by
  rw [← propagatedNaN_eq_quietNaN x hn]
  exact propagated h _ _

theorem payload_fits (h : F.encoding = .ieee) (x : Model F) (hn : isNaN x) :
    nanPayload x < 2 ^ (F.fracWidth - 1) := by
  let q := 2 ^ (F.fracWidth - 1)
  have hw := F.fracWidth_pos
  have hd : 2 ^ F.fracWidth = 2 * q := by
    unfold q
    rw [← Nat.pow_succ']; congr 1; omega
  have hf := fracField_lt_pow2 x
  rw [hd] at hf
  have he : IEEE.isNaN x = true := by simpa [isNaN,h] using hn
  simp only [nanPayload, isSNaN, h, IEEE.isSNaN, he, Bool.true_and,
    and_quietBit_eq_zero_iff, payloadOfNaNField, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hp : fracField x < q
  · simp [Nat.div_eq_of_lt hp, show 2 ^ (F.fracWidth - 1) = q from rfl, hp]
  have hg : 0 < q := by unfold q; positivity
  have hdiv : fracField x / q = 1 := by
    have := Nat.div_lt_of_lt_mul (by omega : fracField x < q * 2)
    have := (Nat.le_div_iff_mul_le hg).mpr (by simpa using le_of_not_gt hp : 1 * q ≤ fracField x)
    omega
  have hl : Nat.log2 (fracField x) = F.fracWidth - 1 := by
    rw [Nat.log2_eq_iff (by omega), show F.fracWidth - 1 + 1 = F.fracWidth by omega]
    exact ⟨le_of_not_gt hp, hd.symm ▸ hf⟩
  unfold q at *
  rw [hdiv, hl]
  simp
  omega

theorem quiet_payload (h : F.encoding = .ieee) (x : Model F) (hn : isNaN x) :
    read (quietNaN x) = .nan (signBit x) false (nanPayload x) := by
  rw [quiet_selected h x hn, retained, ite_eq_left (payload_fits h x hn)]

theorem fused_nan (x y z n : Model F) (m : IEEERoundingMode)
    (hn : chooseNaN3 x y z = some n) : (fmaWithStatus x y z m).value = n := by
  rw [fmaWithStatus_value]
  cases m <;> simp only [fmaWithRounding]
  · rw [Proof.fma_eq_spec, Model.Spec.fma, hn]
  all_goals exact withNaNSelection_of_some _ _ _ hn

theorem root_nan (x n : Model F) (m : IEEERoundingMode)
    (hn : chooseNaN1 x = some n) : (sqrtWithStatus x m).value = n := by
  rw [sqrtWithStatus_value]
  cases m <;> simp only [sqrtWithRounding]
  · rw [Proof.sqrt_eq_spec, Model.Spec.sqrt, hn]
  all_goals exact withNaNSelection_of_some _ _ _ hn

theorem pair_nan (x y n : Model F) (m : IEEERoundingMode)
    (hn : chooseNaN2 x y = some n) :
    (addWithStatus x y m).value = n ∧ (mulWithStatus x y m).value = n ∧
    (divWithStatus x y m).value = n := by
  rw [addWithStatus_value, mulWithStatus_value, divWithStatus_value]
  cases m <;> simp only [addWithRounding, mulWithRounding, divWithRounding]
  · rw [Proof.add_eq_spec, Proof.mul_eq_spec, Proof.div_eq_spec]
    unfold Model.Spec.add Model.Spec.mul Model.Spec.div
    cases hx : toDyadic? x <;> cases hy : toDyadic? y <;>
      simp only [hn, Model.Spec.divSpecial, and_self]
    have hnone := (chooseNaN2_eq_none_iff x y).mpr
      ⟨isNaN_eq_false_of_toDyadic?_some hx, isNaN_eq_false_of_toDyadic?_some hy⟩
    rw [hnone] at hn
    contradiction
  all_goals exact ⟨withNaNSelection_of_some _ _ _ hn, withNaNSelection_of_some _ _ _ hn,
    withNaNSelection_of_some _ _ _ hn⟩

theorem subtraction_nan (x y n : Model F) (m : IEEERoundingMode)
    (hn : chooseNaN2 x (neg y) = some n) :
    (subWithStatus x y m).value = n := (pair_nan _ _ _ m hn).1

end NumericalAdapters.FloatLibBackend.Rich
