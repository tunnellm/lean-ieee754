import FP.IEEE.Software.DecimalFormatting
import FP.IEEE.Software.RoundingCharacterization

/-! Recovery of the original finite word through an actual decimal String. -/
namespace FP.IEEE.Software
open Interchange Text

private theorem distance_on_binary_lattice (a b : ℤ) {h : ℝ} (hh : 0 < h)
    (hne : (a : ℝ) * h ≠ (b : ℝ) * h) :
    h ≤ |(a : ℝ) * h - (b : ℝ) * h| := by
  have hab : a ≠ b := fun e => hne (by rw [e])
  have hi : (1 : ℤ) ≤ |a - b| := by
    have := abs_pos.mpr (sub_ne_zero.mpr hab)
    omega
  have hr : (1 : ℝ) ≤ |(a : ℝ) - b| := by exact_mod_cast hi
  rw [← sub_mul, abs_mul, abs_of_pos hh]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hr hh.le

/-- Separation derived from the two finite mantissa/exponent witnesses.
Both values lie on the lattice for the smaller exponent. -/
theorem representable_relative_separation (F : Format) {x y : ℝ}
    (hx : F.Representable x) (hy : F.Representable y) (hne : x ≠ y) :
    min |x| |y| < (2 : ℝ) ^ F.precision * |x - y| := by
  have step (a b : ℤ) (e f : ℤ) (hef : e ≤ f) (ha : |(a : ℝ)| < (2 : ℝ)^F.precision)
      (hne : (a : ℝ) * (2 : ℝ)^e ≠ (b : ℝ) * (2 : ℝ)^f) :
      |(a : ℝ) * (2 : ℝ)^e| <
        (2 : ℝ)^F.precision * |(a : ℝ) * (2 : ℝ)^e - (b : ℝ) * (2 : ℝ)^f| := by
    let k := b * (2 : ℤ) ^ (f - e).toNat
    have hk : (b : ℝ) * (2 : ℝ)^f = (k : ℝ) * (2 : ℝ)^e := by
      unfold k
      push_cast
      rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hef),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
    have hp : 0 < (2 : ℝ)^e := by positivity
    rw [hk] at hne ⊢
    rw [abs_mul, abs_of_pos hp]
    exact (mul_lt_mul_of_pos_right ha hp).trans_le
      (mul_le_mul_of_nonneg_left (distance_on_binary_lattice a k hp hne) (by positivity))
  obtain ⟨a, e, _, _, ha, rfl⟩ := hx
  obtain ⟨b, f, _, _, hb, rfl⟩ := hy
  rcases le_total e f with hef | hfe
  · exact (min_le_left _ _).trans_lt (step a b e f hef ha hne)
  · rw [abs_sub_comm]
    exact (min_le_right _ _).trans_lt (step b a f e hfe hb hne.symm)

private theorem nearest_recovers_of_relative (F : Format) (mode : RoundingMode)
    (hm : mode = .nearestEven ∨ mode = .nearestAway) {x q T : ℝ} (hx : F.Representable x)
    (hT : (2 : ℝ)^F.precision + 1 ≤ T) (he : |q - x| ≤ |x| / (2 * T)) :
    ¬ Spec.OverflowWithMode F mode q ∧ Spec.roundWithMode F mode q = x := by
  let B : ℝ := (2 : ℝ)^F.precision
  have hB : 0 < B := by dsimp [B]; positivity
  have hTp : 0 < T := by change B + 1 ≤ T at hT; linarith
  have hmax := representable_le_max F x hx
  let h : ℝ := (2 : ℝ) ^ (F.emax - F.fractionBits)
  have hhp : 0 < h := by dsimp [h]; positivity
  change |x| ≤ (B - 1) * h at hmax
  have hstrict : |x| < T * h := hmax.trans_lt
    (mul_lt_mul_of_pos_right (by change B + 1 ≤ T at hT; linarith) hhp)
  have herr : |q - x| < h / 2 := he.trans_lt (by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * T)]
    nlinarith only [hstrict])
  have hq := abs_add_le (q - x) x
  rw [sub_add_cancel] at hq
  have ht : |q| < F.overflowThreshold := by
    change |q| < (B - 1 / 2) * h
    linarith only [hq, herr, hmax]
  have ho : ¬ Spec.OverflowWithMode F mode q := (Spec.noOverflowWithMode_iff F mode q).mpr
    (by rcases hm with rfl | rfl <;> exact ht)
  refine ⟨ho, ?_⟩
  let y := Spec.roundWithMode F mode q
  have hy : F.Representable y := (Spec.roundWithMode_isFiniteRound F mode q ho).1
  by_contra! hn
  have hgap : min |x| |y| < B * |x - y| := representable_relative_separation F hx hy hn.symm
  have hbest : |y - q| ≤ |x - q| := Spec.roundWithMode_nearest F mode hm q x hx
  have hd := abs_add_le (x - q) (q - y)
  rw [sub_add_sub_cancel, abs_sub_comm q y, abs_sub_comm x q] at hd
  rw [abs_sub_comm x q] at hbest
  have hdist : |x - y| * T ≤ |x| := by
    have h₁ : |x - y| ≤ |x| / T := by
      have hh : |x| / T = 2 * (|x| / (2 * T)) := by field_simp
      rw [hh]
      linarith only [he, hd, hbest]
    exact (le_div_iff₀ hTp).mp h₁
  have hxy := abs_add_le (x - y) y
  rw [sub_add_cancel] at hxy
  have hb : B * |x - y| ≤ |x| - |x - y| := by
    have h₁ := mul_le_mul_of_nonneg_right hT (abs_nonneg (x - y))
    change (B + 1) * |x - y| ≤ T * |x - y| at h₁
    linarith only [h₁, hdist]
  exact (not_lt_of_ge (le_min (by linarith [abs_nonneg (x - y)]) (by linarith))) hgap

/-- Any precision satisfying the displayed numerical inequality recovers
every finite word with either nearest mode at each conversion. The proof
includes gradual underflow and the nearest overflow threshold. -/
theorem parse_formatDecimal_finite (I : Interchange) [I.Valid]
    (fmt parse : RoundingMode) (hfmt : fmt = .nearestEven ∨ fmt = .nearestAway)
    (hparse : parse = .nearestEven ∨ parse = .nearestAway)
    (digits : Nat) (hd : 2 ^ I.format.precision + 1 ≤ (10 : Nat) ^ (digits - 1))
    (w : I.Word) (hf : (Datum.decode I w).isFinite = true) :
    (parseDecimal I parse (formatDecimal I fmt digits w).value).map Result.value = some w := by
  have hs : (Datum.decode I w).toRat?.isSome = true := (Datum.toRat?_isSome _).trans hf
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  have hw : I.decode? w = some (x : ℝ) := by
    simpa [hx] using (Datum.toRat?_decode I w).symm
  let r := roundSignificantDecimal fmt (digits - 1) x
  let s := I.negative w
  have hg : DecimalGrammar (formatDecimal I fmt digits w).value s (.finite r.coefficient r.scale) :=
    (formatDecimal_finite_spec I fmt digits w x hx).1
  by_cases hz : x = 0
  · subst x
    simp only [r, roundSignificantDecimal, ↓reduceIte] at hg
    rw [parseDecimal_of_zero I parse hg]
    exact congrArg some (zero_word_of_decode I w (by simpa using hw)).symm
  · let q := decimalRational s r.coefficient r.scale
    have he₀ : |q - x| ≤ |x| / (2 * (10 : ℚ) ^ (digits - 1)) := by
      simp only [q, s, formatDecimal_finite_sign I w x hx hz]
      exact roundSignificantDecimal_nearest_error fmt hfmt (digits - 1) x
    have he : |(q : ℝ) - (x : ℝ)| ≤ |(x : ℝ)| / (2 * (10 : ℝ) ^ (digits - 1)) := by
      exact_mod_cast he₀
    have hD : (2 : ℝ) ^ I.format.precision + 1 ≤ (10 : ℝ) ^ (digits - 1) := by exact_mod_cast hd
    obtain ⟨hno, hval⟩ := nearest_recovers_of_relative I.format parse hparse
      (rat_representable_of_decode I w x hx) hD he
    have hr := roundWithMode_spec I parse q s
    have hv := hr.finite hno
    rw [hval] at hv
    have hsign := hr.sign
    have hxn : (x : ℝ) ≠ 0 := by exact_mod_cast hz
    have hsr (sign : Bool) : Spec.realSign (x : ℝ) sign = s := by
      have hneg : (x : ℝ) < 0 ↔ x < 0 := by exact_mod_cast (Iff.rfl : x < 0 ↔ x < 0)
      simp only [Spec.realSign, hxn, if_false, hneg, s, formatDecimal_finite_sign I w x hx hz]
    rw [if_neg hno, hval, hsr] at hsign
    rw [parseDecimal_of_finite I parse hg]
    exact congrArg some (finite_word hv hw hsign)

theorem parse_formatDecimal32 (fmt parse : RoundingMode)
    (hfmt : fmt = .nearestEven ∨ fmt = .nearestAway)
    (hparse : parse = .nearestEven ∨ parse = .nearestAway)
    (digits : Nat) (hd : 9 ≤ digits) (w : fp32.Word) (hf : (Datum.decode fp32 w).isFinite = true) :
    (parseDecimal32 parse (formatDecimal32 fmt digits w).value).map Result.value = some w := by
  apply parse_formatDecimal_finite fp32 fmt parse hfmt hparse digits _ w hf
  exact (show 2 ^ fp32.format.precision + 1 ≤ (10 : Nat)^8 by decide +kernel).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem parse_formatDecimal64 (fmt parse : RoundingMode)
    (hfmt : fmt = .nearestEven ∨ fmt = .nearestAway)
    (hparse : parse = .nearestEven ∨ parse = .nearestAway)
    (digits : Nat) (hd : 17 ≤ digits) (w : fp64.Word) (hf : (Datum.decode fp64 w).isFinite = true) :
    (parseDecimal64 parse (formatDecimal64 fmt digits w).value).map Result.value = some w := by
  apply parse_formatDecimal_finite fp64 fmt parse hfmt hparse digits _ w hf
  exact (show 2 ^ fp64.format.precision + 1 ≤ (10 : Nat)^16 by decide +kernel).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem parse_formatDecimal_infinity {I : Interchange} [I.Valid] (fmt parse : RoundingMode)
    (digits : Nat) (s : Bool) :
    parseDecimal I parse (formatDecimal I fmt digits (Datum.infinity s).encode).value =
      some (Result.pure (Datum.infinity s).encode) := by
  rw [formatDecimal_infinity]
  exact parseDecimal_of_special I parse (renderSpecialString_decimalGrammar s .infinity) trivial

theorem parse_formatDecimal_quietNaN {I : Interchange} [I.Valid] (fmt parse : RoundingMode)
    (digits : Nat) (s : Bool) (f : BitVec I.format.fractionBits) (hn : f ≠ 0#I.format.fractionBits)
    (hq : I.quietBit f = true) :
    parseDecimal I parse (formatDecimal I fmt digits (Datum.quietNaN s f hn hq).encode).value =
      some (Result.pure (Datum.quietNaN s f hn hq).encode) := by
  simp only [formatDecimal_quietNaN, Result.pure]
  rw [parseDecimal_of_special I parse
    (renderSpecialString_decimalGrammar s (.nan false (I.payload f).toNat)) (I.payload f).isLt]
  simp only [specialResult, Bool.false_eq_true, if_false, makeQuietNaN, Datum.encode, Datum.fields,
    quietFraction_renderedPayload, quietFraction_of_quiet I f hq]

theorem parse_formatDecimal_signalingNaN {I : Interchange} [I.Valid] (fmt parse : RoundingMode)
    (digits : Nat) (s : Bool) (f : BitVec I.format.fractionBits) (hn : f ≠ 0#I.format.fractionBits)
    (hs : I.quietBit f = false) :
    parseDecimal I parse (formatDecimal I fmt digits (Datum.signalingNaN s f hn hs).encode).value =
      some ⟨(makeQuietNaN I s f).encode, Flags.singleton .invalid⟩ := by
  simp only [formatDecimal_signalingNaN, Result.pure]
  rw [parseDecimal_of_special I parse
    (renderSpecialString_decimalGrammar s (.nan true (I.payload f).toNat)) (I.payload f).isLt]
  simp only [specialResult, if_true, makeQuietNaN, Datum.encode, Datum.fields,
    quietFraction_renderedPayload]

end FP.IEEE.Software
