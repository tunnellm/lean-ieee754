import FloatLibNumericalAdapter.Reported
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Exact
import NumericalAdapters.ReportedMixed

namespace NumericalAdapters.FloatLibBackend.Rich
open FloatLib.Floats.Formats.BinaryInterchange
open Model

private theorem decoded {F : FloatFormat} (x : Model F) (hf : isFinite x = true) :
    toDyadic? x = some (finiteDyadic x hf) := by
  obtain ⟨d,h⟩ := exists_toDyadic?_of_isFinite hf
  rwa [finiteDyadic_eq_of_toDyadic hf h]

private theorem realValue {F : FloatFormat} (x : Model F) (hf : isFinite x = true) :
    (finiteDyadic x hf).toReal = toReal x := by
  simp [toReal_eq, decoded x hf]

theorem widenGrid (S D : FloatFormat) (hs : S.isIEEE = true) (hd : D.isIEEE = true)
    (hne : S.expWidth ≠ D.expWidth) (hw : S.fracWidth ≤ D.fracWidth)
    (he : D.minSubnormalExponent ≤ S.minSubnormalExponent)
    (hm : toReal (posMaxFinite S) ≤ toReal (posMaxFinite D)) (m : FourMode) :
    ReportedMixed.ExactWidening (finiteDecode S) ((convert S D).op m) := by
  intro x y hx
  obtain ⟨hf,rfl⟩ := finiteDecode_some hx
  have hb := (abs_toReal_le_posMaxFinite_of_isIEEE_of_isFinite x hs hf).trans hm
  have hbd := hb
  rw [← realValue x hf] at hbd
  have hn := isNaN_eq_false_of_isFinite_eq_true x hf
  have hi := isInf_eq_false_of_isFinite_eq_true x hf
  have hdiff : S ≠ D := fun e => hne (congrArg FloatFormat.expWidth e)
  have hr (k : IEEERoundingMode) :
      isFinite (castWithRounding S D x k) = true ∧
      toReal (castWithRounding S D x k) = toReal x := by
    obtain ⟨ha,hc⟩ := toDyadic?_significand_lt_and_minSubnormalExponent_le x (decoded x hf)
    have exactRound := roundDyadicWithRounding_of_representable D hd k (finiteDyadic x hf)
      (ha.trans_le (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hw 1)))
      (he.trans hc) hbd
    rw [realValue x hf] at exactRound
    cases k
    · have ht := isFinite_cast_of_abs_toReal_le_posMaxFinite x hd hf hb
      exact ⟨ht, cast_exact_of_gridExtension x hs hd hw he hf ht⟩
    all_goals simpa [castWithRounding, hn, hi, hdiff, hne] using exactRound
  obtain ⟨ht,hv⟩ := hr (direction m)
  change finiteDecode D (castWithStatus S D x (direction m)).value = _ ∧
    report (castWithStatus S D x (direction m)).status = _
  rw [castWithStatus_value, cast_flags]
  refine ⟨by simp [finiteDecode,ht,hv], ?_⟩
  have hc := (cmpDyadic_eq_iff (finiteDyadic x hf) (finiteDyadic _ ht)).mpr
    (by rw [realValue, realValue, hv])
  have ho := dyadicRoundingOverflows_eq_false_of_abs_toReal_le_posMaxFinite D (direction m) _ hbd
  simp [castFlags,hn,hi,dyadicRoundingStatus,ho,ht,hc]
  funext e
  cases e <;> rfl

theorem widen (m : FourMode) :
    ReportedMixed.ExactWidening (finiteDecode .binary32) ((convert .binary32 .binary64).op m) := by
  apply widenGrid _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← Dyadic.toReal_maxFiniteDyadic, ← Dyadic.toReal_maxFiniteDyadic]
  exact ((cmpDyadic_lt_iff _ _).mp (by decide +kernel)).le

end NumericalAdapters.FloatLibBackend.Rich
