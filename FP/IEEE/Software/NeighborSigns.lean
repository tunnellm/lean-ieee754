import FP.IEEE.Software.Neighbors

/-! Signed zero at the endpoints of a neighbor step. -/
namespace FP.IEEE.Software
open Interchange

/-- A rounded zero inherits the sign of the exact input, with the supplied
zero sign used only when that input is already zero. -/
theorem rounded_zero_sign (I : Interchange) [I.Valid] (m : RoundingMode)
    (x : ℚ) (s : Bool) (h : I.decode? (roundWithMode I m x s).value = some 0) :
    I.negative (roundWithMode I m x s).value = Spec.realSign (x : ℝ) s := by
  have hr := roundWithMode_spec I m x s
  rw [hr.sign]
  split
  · rfl
  · rename_i hn
    have he := Option.some.inj ((hr.finite hn).symm.trans h)
    simp [he, Spec.realSign]

/-- At either zero crossing the half-spacing probe stays on the input
side of zero. An upward step lands on −0 and a downward step on +0. -/
theorem next_zero_sign (I : Interchange) [I.Valid] (up : Bool) (a : I.Word) (q : ℚ)
    (ha : (Datum.decode I a).toRat? = some q)
    (hz : I.decode? (next I up a).value = some 0) :
    I.negative (next I up a).value = up := by
  have hp : 0 < I.format.minSubnormal := by unfold Format.minSubnormal; positivity
  have hq := rat_representable_of_decode I a q ha
  have hstep : if up then (q : ℝ) < 0 else 0 < (q : ℝ) := by
    cases up
    · rcases nextDown_finite_spec I a q ha with ⟨y, hy, _, hlt, _⟩ | ⟨hi, _⟩
      · have he := Option.some.inj (hy.symm.trans hz)
        exact he ▸ hlt
      · rw [← Datum.toRat?_decode, ← nextDown, hi] at hz
        simp at hz
    · rcases nextUp_finite_spec I a q ha with ⟨y, hy, _, hlt, _⟩ | ⟨hi, _⟩
      · have he := Option.some.inj (hy.symm.trans hz)
        exact he ▸ hlt
      · rw [← Datum.toRat?_decode, ← nextUp, hi] at hz
        simp at hz
  rw [next_finite I up a q ha] at hz ⊢
  change I.negative (roundWithMode I (neighborMode up) (neighborProbe I.format up q) false).value = up
  rw [rounded_zero_sign _ _ _ _ hz, neighborProbe_cast]
  cases up
  · have hg := representable_gap I.format 0 q I.format.representable_zero hq hstep
    have hpos : 0 < (q : ℝ) - I.format.minSubnormal / 2 := by linarith
    simp [Spec.realSign, hpos.ne', not_lt.mpr hpos.le]
  · have hg := representable_gap I.format q 0 hq I.format.representable_zero hstep
    have hneg : (q : ℝ) + I.format.minSubnormal / 2 < 0 := by linarith
    simp [Spec.realSign, hneg.ne, hneg]

/-- Both encodings of zero have the same neighbors, including all flags. -/
theorem next_zero_input (I : Interchange) [I.Valid] (up s t : Bool) :
    next I up (Datum.zero s).encode = next I up (Datum.zero t).encode := by
  rw [next_finite I up _ 0 (by simp), next_finite I up _ 0 (by simp)]

/-- Recover the actual encoding after proving a zero projection. -/
theorem zero_word_of_decode (I : Interchange) [I.Valid] (w : I.Word)
    (h : I.decode? w = some 0) :
    w = (Datum.zero (I.negative w)).encode := by
  have hd : ∀ d : Datum I, d.toRat? = some 0 → d = .zero d.fields.negative := by
    intro d
    cases d with
    | zero => intro; rfl
    | subnormal s f hf =>
      have hn : f.toNat ≠ 0 := by
        intro h0
        exact hf (BitVec.eq_of_toNat_eq (by simpa using h0))
      cases s <;> simp [Datum.toRat?, Datum.isFinite, Datum.fields, Fields.rationalValue, hn]
        <;> exact (by positivity)
    | normal s e f he _ =>
      have hp : (0 : ℚ) < 2 ^ I.format.fractionBits := by positivity
      have hf : (0 : ℚ) ≤ f.toNat := by positivity
      cases s <;> simp [Datum.toRat?, Datum.isFinite, Datum.fields, Fields.rationalValue, he]
        <;> exact ⟨by linarith, by positivity⟩
    | _ => simp [Datum.toRat?, Datum.isFinite]
  rw [← Datum.toRat?_decode] at h
  have hz : (Datum.decode I w).toRat? = some 0 := by
    cases he : (Datum.decode I w).toRat? <;> simp [he] at h ⊢
    exact h
  have hs : (Datum.decode I w).fields.negative = I.negative w := by
    simpa [Datum.encode] using congrArg I.negative (Datum.encode_decode I w)
  simpa only [Datum.encode_decode, hs] using congrArg Datum.encode (hd _ hz)

theorem next_zero_word (I : Interchange) [I.Valid] (up : Bool) (a : I.Word) (q : ℚ)
    (ha : (Datum.decode I a).toRat? = some q)
    (hz : I.decode? (next I up a).value = some 0) :
    (next I up a).value = (Datum.zero up).encode := by
  simpa only [next_zero_sign I up a q ha hz] using zero_word_of_decode I _ hz

/-- A least-magnitude input stepping toward zero reaches that exact zero
word. There is no prior assumption about the projected result. -/
theorem next_minSubnormal (I : Interchange) [I.Valid] (up : Bool) (a : I.Word) (q : ℚ)
    (ha : (Datum.decode I a).toRat? = some q)
    (hq : (q : ℝ) = if up then -I.format.minSubnormal else I.format.minSubnormal) :
    (next I up a).value = (Datum.zero up).encode := by
  have hp : 0 < I.format.minSubnormal := by unfold Format.minSubnormal; positivity
  have hr := rat_representable_of_decode I a q ha
  have hz := I.format.representable_zero
  apply next_zero_word I up a q ha
  cases up <;> simp only [Bool.false_eq_true, if_false, if_true] at hq
  · rcases nextDown_finite_spec I a q ha with ⟨y, hy, hrep, hlt, hmax⟩ | ⟨_, h⟩
    · have h1 := hmax 0 hz (by linarith)
      have h2 := representable_gap I.format y q hrep hr hlt
      exact hy.trans (congrArg some (by linarith))
    · linarith [h 0 hz]
  · rcases nextUp_finite_spec I a q ha with ⟨y, hy, hrep, hlt, hmin⟩ | ⟨_, h⟩
    · have h1 := hmin 0 hz (by linarith)
      have h2 := representable_gap I.format q y hr hrep hlt
      exact hy.trans (congrArg some (by linarith))
    · linarith [h 0 hz]

/-- Both signs of zero step to the least nonzero magnitude in the
requested direction. -/
theorem next_from_zero (I : Interchange) [I.Valid] (up s : Bool) :
    I.decode? (next I up (Datum.zero s).encode).value =
      some (if up then I.format.minSubnormal else -I.format.minSubnormal) := by
  have hp : 0 < I.format.minSubnormal := by unfold Format.minSubnormal; positivity
  have hprec : (1 : ℝ) < 2 ^ I.format.precision :=
    one_lt_pow₀ (by norm_num) (by simp [Format.precision])
  have he := sub_le_sub_right I.format.exponent_order (I.format.fractionBits : ℤ)
  have hz := I.format.representable_zero
  cases up
  · have hr : I.format.Representable (-I.format.minSubnormal) :=
      ⟨-1, _, le_rfl, he, by simpa using hprec, by simp [Format.minSubnormal]⟩
    rcases nextDown_finite_spec I (Datum.zero s).encode 0 (by simp) with
      ⟨y, hy, hrep, hlt, hmax⟩ | ⟨_, h⟩
    · norm_num at hlt hmax
      have h1 := hmax _ hr (by linarith)
      have h2 := representable_gap I.format y 0 hrep hz hlt
      simpa [nextDown, show y = -I.format.minSubnormal by linarith] using hy
    · have := h _ hr
      norm_num at this
      linarith
  · have hr : I.format.Representable I.format.minSubnormal :=
      ⟨1, _, le_rfl, he, by simpa using hprec, by simp [Format.minSubnormal]⟩
    rcases nextUp_finite_spec I (Datum.zero s).encode 0 (by simp) with
      ⟨y, hy, hrep, hlt, hmin⟩ | ⟨_, h⟩
    · norm_num at hlt hmin
      have h1 := hmin _ hr hp
      have h2 := representable_gap I.format 0 y hz hrep hlt
      simpa [nextUp, show y = I.format.minSubnormal by linarith] using hy
    · have := h _ hr
      norm_num at this
      linarith

end FP.IEEE.Software
