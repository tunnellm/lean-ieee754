import FP.Adapters.ReportedIEEE
import FP.IEEE.Software.WordRounding

/-! Determinacy of the scoped arithmetic contracts. Language-level choices
such as NaN propagation are those of FP's interchange binding. -/
namespace FP.Adapters.ArithmeticAudit
open FP.IEEE Interchange Software ReportedIEEE

variable {I : Interchange} [I.Valid] {a b : I.Word}



omit [I.Valid] in
private theorem decoded (h : Datum.decode I a = Datum.decode I b) : a = b := by
  simpa using congrArg Datum.encode h

theorem quiet_word (ha : (Datum.decode I a).classify = .quietNaN)
    (hb : (Datum.decode I b).classify = .quietNaN)
    (hs : (Datum.decode I a).fields.negative = (Datum.decode I b).fields.negative)
    (hp : I.payload (Datum.decode I a).fields.fraction =
      I.payload (Datum.decode I b).fields.fraction) : a = b := by
  have le : ∀ x y : Datum I, x.classify = .quietNaN → y.classify = .quietNaN →
      x.fields.negative = y.fields.negative →
      I.payload x.fields.fraction = I.payload y.fields.fraction →
      totalOrder I x.encode y.encode = true := by
    intro x y hx hy he hp
    have info : ∀ d : Datum I, d.classify = .quietNaN →
        d.isNaN = true ∧ d.isSignaling = false := by
      intro d hd
      cases d <;> simp [Datum.classify, Datum.isNaN, Datum.isSignaling] at hd ⊢
      all_goals split at hd <;> contradiction
    obtain ⟨nx,sx⟩ := info x hx
    obtain ⟨ny,sy⟩ := info y hy
    rw [totalOrder_nan x y nx ny he]
    cases x.fields.negative <;> simp [sx, sy, hp]
  exact totalOrder_antisymm I a b (by simpa using le _ _ ha hb hs hp)
    (by simpa using le _ _ hb ha hs.symm hp.symm)

variable {r t : Result I.Word} {m : RoundingMode}



theorem invalid_word (h : Spec.InvalidResult I r) (k : Spec.InvalidResult I t) :
    r.value = t.value :=
  quiet_word h.quiet k.quiet (h.positive.trans k.positive.symm) (h.payload.trans k.payload.symm)

variable {A B C : Interchange}

theorem converted_nan {d : Datum A} (h : Spec.ConvertedNaN A I d a)
    (k : Spec.ConvertedNaN A I d b) : a = b :=
  quiet_word h.quiet k.quiet (h.sign.trans k.sign.symm)
    (BitVec.eq_of_toNat_eq (h.payload.trans k.payload.symm))

omit [I.Valid] in
private theorem exact_result {p : Result I.Word → Prop} (ht : p t)
    (flags : UniqueFlags p) (word : ∀ ⦃u v⦄, p u → p v → u.value = v.value) :
    p r ↔ r = t := by
  refine ⟨fun hr => ?_, fun h => h.symm ▸ ht⟩
  have hw := word hr ht
  have hf := flags hr ht
  cases r
  cases t
  congr

private theorem mixed_nan {x : Datum A} {y : Datum B}
    (h : Spec.MixedNaN A B I x y r) (k : Spec.MixedNaN A B I x y t) :
    r.value = t.value := by
  have p := h.1
  have q := k.1
  split_ifs at p q <;> exact converted_nan p q

theorem mixed_iff (op : BinaryOp) (x : A.Word) (y : B.Word) :
    Spec.MixedArithmetic A B I op m x y r ↔ r = mixedBinary A B I op m x y := by
  refine exact_result (mixedBinary_spec _ _ _ _ _ _ _) (mixed_flags _ _ _) ?_
  unfold Spec.MixedArithmetic
  generalize Spec.mixedCase _ _ _ _ _ _ = c
  cases c <;> intro _ _ h k
  · exact mixed_nan h k
  · exact invalid_word h k
  · exact decoded (h.1.trans k.1.symm)
  · exact rounded_word h k

theorem division_iff (x : A.Word) (y : B.Word) :
    Spec.Division A B I m x y r ↔ r = mixedDiv A B I m x y := by
  refine exact_result (mixedDiv_spec _ _ _ _ _ _) (division_flags _ _) ?_
  unfold Spec.Division
  generalize Spec.divisionCase _ _ _ _ = c
  cases c <;> intro _ _ h k
  · exact mixed_nan h k
  · exact invalid_word h k
  · exact decoded (h.1.trans k.1.symm)
  · exact decoded (h.1.trans k.1.symm)
  · exact decoded (h.1.trans k.1.symm)
  · exact rounded_word h k

theorem fma_iff (x : A.Word) (y : B.Word) (z : C.Word) :
    Spec.Fma A B C I m x y z r ↔ r = mixedFma A B C I m x y z := by
  refine exact_result (mixedFma_spec _ _ _ _ _ _ _ _) (fma_flags _ _ _) ?_
  unfold Spec.Fma
  generalize Spec.fmaCase _ _ _ _ _ _ _ = c
  cases c <;> intro _ _ h k
  · have p := h.1
    have q := k.1
    split_ifs at p q <;> exact converted_nan p q
  · exact invalid_word h k
  · exact decoded (h.1.trans k.1.symm)
  · exact rounded_word h k

theorem sqrt_iff (x : A.Word) : Spec.Sqrt A I m x r ↔ r = mixedSqrt A I m x := by
  refine exact_result (mixedSqrt_spec _ _ _ _) (sqrt_flags _) ?_
  intro _ _ h k
  unfold Spec.Sqrt at h k
  dsimp only at h k
  split_ifs at h k
  · exact converted_nan h.1 k.1
  · exact decoded (h.1.trans k.1.symm)
  · exact invalid_word h k
  · exact decoded (h.1.trans k.1.symm)
  · exact invalid_word h k
  · exact rounded_word h k

theorem conversion_iff (x : A.Word) : Spec.Conversion A I m x r ↔ r = convert A I m x := by
  refine exact_result (convert_spec _ _ _ _) (convert_flags _) ?_
  intro _ _ h k
  unfold Spec.Conversion at h k
  dsimp only at h k
  split_ifs at h k
  · exact converted_nan h.1 k.1
  · exact decoded (h.1.trans k.1.symm)
  · exact rounded_word h k

omit [I.Valid] in
private theorem nan_operand {x y : Datum I} {op : BinaryOp}
    (h : Spec.arithmeticCase I op m x y = .nan) :
    ∃ d, Spec.nanChoice [x,y] = some d := by
  have hn : (x.isNaN || y.isNaN) = true := by
    by_contra hk
    unfold Spec.arithmeticCase at h
    dsimp only at h
    rw [if_neg hk] at h
    split_ifs at h
  unfold Spec.nanChoice
  cases hx : x.isSignaling <;> cases hy : y.isSignaling <;>
    simp [List.find?, hx, hy]
  cases ha : x.isNaN <;> simp_all

theorem binary_iff (op : BinaryOp) (x y : I.Word) :
    Spec.Arithmetic I op m x y r ↔ r = Software.binary I op m x y := by
  refine exact_result (binary_spec _ _ _ _ _) (arithmetic_flags _ _ _) ?_
  unfold Spec.Arithmetic
  generalize he : Spec.arithmeticCase _ _ _ _ _ = c
  cases c <;> intro _ _ h k
  · obtain ⟨d,hd⟩ := nan_operand he
    obtain ⟨hs,hp⟩ := h.selected d hd
    obtain ⟨ks,kp⟩ := k.selected d hd
    exact quiet_word h.quiet k.quiet (hs.trans ks.symm) (hp.trans kp.symm)
  · exact invalid_word h k
  · exact decoded (h.1.trans k.1.symm)
  · exact rounded_word h k

theorem nonzero_sign {x : ℝ} (ha : I.decode? a = some x) (hx : x ≠ 0) :
    I.negative a = true ↔ x < 0 := by
  change (words I).negative a = true ↔ _
  rw [← (conforms I).sign a]
  rw [← (RichIEEE.reader I).agrees] at ha
  cases he : (RichIEEE.reader I).read a <;> rw [he] at ha <;>
    simp_all [NumericalAdapters.Observation.Negative, NumericalAdapters.Observation.toReal?]

/-- Same-format conversion preserves all finite bits, including negative zero. -/
theorem convert_self_finite (mode : RoundingMode) (q : ℚ)
    (h : (Datum.decode I a).toRat? = some q) :
    convert I I mode a = Result.pure a := by
  rw [convert_finite _ _ _ _ _ h]
  have ha : I.decode? a = some (q : ℝ) := by rw [← Datum.toRat?_decode, h]; rfl
  obtain ⟨hv,hf⟩ := roundWithMode_exact I mode _ (Datum.decode I a).fields.negative
    (rat_representable_of_decode _ _ _ h)
  have hs : I.negative (roundWithMode I mode q (Datum.decode I a).fields.negative).value =
      I.negative a := by
    by_cases hz : (q : ℝ) = 0
    · rw [hz] at hv
      rw [rounded_zero_sign _ _ _ _ hv, Spec.realSign, if_pos hz, ← Fields.negative_pack]
      change I.negative (Datum.decode I a).encode = _
      rw [Datum.encode_decode]
    · exact Bool.eq_iff_iff.mpr ((nonzero_sign hv hz).trans (nonzero_sign ha hz).symm)
  exact (show ∀ r : Result I.Word, r.value = a → r.flags = Flags.empty → r = Result.pure a
    from fun ⟨_,_⟩ h k => by simp_all [Result.pure]) _ (finite_word hv ha hs) hf

/-- A same-format conversion is an identity except for signaling NaNs.
Those inputs are quieted without changing sign or payload and raise invalid. -/
theorem convert_self (mode : RoundingMode) (a : I.Word) :
    let d := Datum.decode I a
    convert I I mode a =
      if d.isSignaling then
        ⟨(makeQuietNaN I d.fields.negative d.fields.fraction).encode, fun e => e == .invalid⟩
      else Result.pure a := by
  dsimp only
  cases he : (Datum.decode I a).toRat? with
  | some q =>
    rw [convert_self_finite mode q he]
    have h : (Datum.decode I a).isSignaling = false := by
      revert he
      cases Datum.decode I a <;> simp [Datum.toRat?, Datum.isFinite, Datum.isSignaling]
    simp [h]
  | none =>
    symm
    apply (conversion_iff a).mp
    unfold Spec.Conversion
    dsimp only
    have ha : (Datum.decode I a).encode = a := Datum.encode_decode _ _
    generalize Datum.decode I a = d at he ha ⊢
    subst a
    cases d <;> simp [Datum.toRat?, Datum.isFinite] at he
    · simp [Datum.isSignaling, Datum.isNaN, Datum.isInfinite, Result.pure, Datum.fields]
    · simp [Datum.isSignaling, Datum.isNaN, Result.pure, Flags.empty]
      constructor <;> simp [Datum.classify, Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ _)]
    · simp [Datum.isSignaling, Datum.isNaN]
      constructor <;> simp [makeQuietNaN, Datum.classify, Datum.fields, quietFraction_payload,
        Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ _)]



variable {x : A.Word} {y : B.Word} {z : C.Word} {p q u : ℚ}

theorem binary_zero (op : BinaryOp) (hx : (Datum.decode A x).toRat? = some p)
    (hy : (Datum.decode B y).toRat? = some q) (hz : binaryExact op p q = 0) :
    let a := Datum.decode A x
    let b := Datum.decode B y
    let s := a.fields.negative
    let t := if op = .sub then !b.fields.negative else b.fields.negative
    mixedBinary A B I op m x y = Result.pure (Datum.zero
      (if op = .mul then s ^^ t else if a.isZero && b.isZero && (s == t) then s
       else decide (m = .towardNegative))).encode := by
  rw [mixedBinary_finite _ _ _ _ _ _ _ _ _ hx hy, hz, exact_zero]
  rfl

theorem fused_zero (hx : (Datum.decode A x).toRat? = some p)
    (hy : (Datum.decode B y).toRat? = some q) (hz : (Datum.decode C z).toRat? = some u)
    (he : p * q + u = 0) :
    let a := Datum.decode A x
    let b := Datum.decode B y
    let c := Datum.decode C z
    let s := a.fields.negative ^^ b.fields.negative
    mixedFma A B C I m x y z = Result.pure (Datum.zero
      (if (a.isZero || b.isZero) && c.isZero && (s == c.fields.negative)
       then s else decide (m = .towardNegative))).encode := by
  rw [mixedFma_finite _ _ _ _ _ _ _ _ _ _ _ hx hy hz, he, exact_zero]
  rfl

private theorem signaling_nan {J : Interchange} (d : Datum J) :
    d.isSignaling = true → d.isNaN = true := by cases d <;> simp [Datum.isSignaling, Datum.isNaN]

theorem fused_invalid :
    let a := Datum.decode A x
    let b := Datum.decode B y
    let c := Datum.decode C z
    (mixedFma A B C I m x y z).flags .invalid = true ↔
      a.isSignaling ∨ b.isSignaling ∨ c.isSignaling ∨
      (a.isZero ∧ b.isInfinite) ∨ (a.isInfinite ∧ b.isZero) ∨
      (¬ (a.isNaN ∨ b.isNaN ∨ c.isNaN) ∧ (a.isInfinite ∨ b.isInfinite) ∧
        c.isInfinite ∧ ((a.fields.negative ^^ b.fields.negative) != c.fields.negative)) := by
  have h := mixedFma_spec A B C I m x y z
  unfold Spec.Fma Spec.fmaCase at h
  dsimp only at h ⊢
  generalize mixedFma A B C I m x y z = r at h ⊢
  generalize Datum.decode A x = a, Datum.decode B y = b, Datum.decode C z = c at h ⊢
  by_cases hn : (a.isNaN || b.isNaN || c.isNaN) = true
  · rw [if_pos hn] at h
    rw [h.2.1]
    simp only [Bool.or_eq_true, or_assoc] at hn
    simp [hn, Spec.invalidProduct, or_assoc]
  rw [if_neg hn] at h
  simp only [Bool.or_eq_true, or_assoc, not_or] at hn
  have sa := mt (signaling_nan a) hn.1
  have sb := mt (signaling_nan b) hn.2.1
  have sc := mt (signaling_nan c) hn.2.2
  simp only [or_iff_right sa, or_iff_right sb, or_iff_right sc,
    or_iff_right hn.1, or_iff_right hn.2.1, hn.2.2]
  by_cases hp : Spec.invalidProduct a b = true
  · rw [if_pos hp] at h
    exact iff_of_true ((h.flags _).2 rfl)
      (by rw [← or_assoc]; exact Or.inl (by simpa [Spec.invalidProduct] using hp))
  rw [if_neg hp] at h
  rw [← or_assoc, or_iff_right (by simpa [Spec.invalidProduct] using hp)]
  split_ifs at h
  · rename_i hk
    exact iff_of_true ((h.flags _).2 rfl) (by simpa [and_assoc] using hk)
  · rename_i hk _
    rw [h.2]
    simpa [Flags.empty, and_assoc] using hk
  · rename_i hk _ _
    rw [h.2]
    simpa [Flags.empty, and_assoc] using hk
  · rename_i hk _ _
    rw [h.flags.invalid]
    simpa [and_assoc] using hk

omit [I.Valid] in
theorem mixed_nan_source (a : Datum A) (b : Datum B)
    (hn : (a.isNaN || b.isNaN) = true) (h : Spec.MixedNaN A B I a b r) :
    if Spec.chooseLeftNaN a b then a.isNaN ∧ Spec.ConvertedNaN A I a r.value
    else b.isNaN ∧ Spec.ConvertedNaN B I b r.value := by
  have hp := h.1
  split_ifs at hp ⊢ with he
  · refine ⟨?_,hp⟩
    simp [Spec.chooseLeftNaN] at he
    exact he.elim (signaling_nan _) And.right
  · refine ⟨?_,hp⟩
    by_contra hb
    have hs := mt (signaling_nan b) hb
    have ha := (Bool.or_eq_true _ _).mp hn |>.resolve_right hb
    simp [Spec.chooseLeftNaN, ha, Bool.eq_false_iff.mpr hs] at he

omit [I.Valid] in
theorem fused_nan_source (a : Datum A) (b : Datum B) (c : Datum C)
    (hn : (a.isNaN || b.isNaN || c.isNaN) = true) (h : Spec.FmaNaN A B C I a b c r) :
    if a.isSignaling then a.isNaN ∧ Spec.ConvertedNaN A I a r.value
    else if b.isSignaling then b.isNaN ∧ Spec.ConvertedNaN B I b r.value
    else if c.isSignaling then c.isNaN ∧ Spec.ConvertedNaN C I c r.value
    else if a.isNaN then a.isNaN ∧ Spec.ConvertedNaN A I a r.value
    else if b.isNaN then b.isNaN ∧ Spec.ConvertedNaN B I b r.value
    else c.isNaN ∧ Spec.ConvertedNaN C I c r.value := by
  have hp := h.1
  split_ifs at hp ⊢ with sa sb sc na nb
  · exact ⟨signaling_nan _ sa,hp⟩
  · exact ⟨signaling_nan _ sb,hp⟩
  · exact ⟨signaling_nan _ sc,hp⟩
  · exact ⟨na,hp⟩
  · exact ⟨nb,hp⟩
  · exact ⟨by simpa [na, nb] using hn, hp⟩

end FP.Adapters.ArithmeticAudit
