import FP.IEEE.Software.DecimalRoundTrip
import FP.IEEE.Software.HexFormatting
import FP.IEEE.Software.FromInteger
import FP.IEEE.Software.ToInteger
import FP.IEEE.Software.Remainder
import FP.IEEE.Software.Predicates
import FP.IEEE.Software.Division
import FP.IEEE.Software.FMA
import FP.IEEE.Software.Sqrt
import FP.IEEE.FlagGroups

/-! Local results and default handling. A contract constrains the local
indicators even if every corresponding incoming bit was already set. -/
namespace FP.IEEE
open Interchange

namespace Spec.RoundingFlags
variable {F : Format} {m : RoundingMode} {x : ℝ} {f : Flags}

theorem overflow_events (h : RoundingFlags F m x f) (ho : f .overflow = true) :
    f .inexact = true ∧ f .underflow = false :=
  ⟨h.inexact.mpr (.inl (h.overflow.mp ho)), Bool.eq_false_iff.mpr
    (fun hu => (h.underflow.mp hu).1 (h.overflow.mp ho))⟩

theorem tiny_events (h : RoundingFlags F m x f) :
    f .underflow = true ↔ TinyWithMode F m x ∧ f .inexact = true := by
  have hbound : F.minNormal ≤ F.maxFinite := by
    have ha := Software.pow_emax_le_maxFinite F
    have hb : (2 : ℝ) ^ F.emax ≤ F.maxFinite := by
      rw [← Software.maxFinite_cast]
      simpa using (Rat.cast_le (K := ℝ)).mpr ha
    exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) F.exponent_order).trans hb
  rw [h.underflow, h.inexact]
  constructor
  · exact fun ⟨_,ne,t⟩ => ⟨t,.inr ne⟩
  · rintro ⟨t,disj⟩
    have no : ¬ OverflowWithMode F m x := not_lt.mpr (t.2.le.trans hbound)
    exact ⟨no,disj.resolve_left no,t⟩

theorem exact_clear (h : RoundingFlags F m x f)
    (ho : ¬ OverflowWithMode F m x) (he : roundWithMode F m x = x) :
    f = Flags.empty := by
  funext e
  have hi := Bool.eq_false_iff.mpr (mt h.inexact.mp (by simp [ho,he]))
  cases e
  · exact h.invalid
  · exact h.divideByZero
  · exact Bool.eq_false_iff.mpr (mt h.overflow.mp ho)
  · exact Bool.eq_false_iff.mpr (mt h.tiny_events.mp (by simp [hi]))
  · exact hi

end Spec.RoundingFlags

namespace Software.Audit

/-- The specific local result meets the mathematical obligation. The same
operation executed in any environment returns that word and exactly the
union of the incoming and locally raised indicators. -/
structure Delivery (op : RoundingMode → Result α)
    (spec : RoundingMode → Result α → Prop) : Prop where
  localResult : ∀ m, spec m (op m)
  execution : ∀ env : Env, (env.run op).1 = (op env.mode).value ∧
    (env.run op).2.mode = env.mode ∧
    ∀ e, (env.run op).2.flags e = true ↔ env.flags e = true ∨ (op env.mode).flags e = true

theorem deliver {op : RoundingMode → Result α} {spec : RoundingMode → Result α → Prop}
    (h : ∀ m, spec m (op m)) : Delivery op spec :=
  ⟨h,fun env => ⟨rfl,rfl,env.run_indicator op⟩⟩

/-- The destination is fixed. Every input format is chosen independently.
The real specifications include the exceptional cases and word signs. -/
structure Arithmetic (I : Interchange) [I.Valid] [I.IntegralRange] : Prop where
  basic : ∀ op (a b : I.Word), Delivery (fun m => binary I op m a b)
    (fun m => Spec.Arithmetic I op m a b)
  mixed : ∀ (A B : Interchange) op (a : A.Word) (b : B.Word),
    Delivery (fun m => mixedBinary A B I op m a b) (fun m => Spec.MixedArithmetic A B I op m a b)
  quotient : ∀ (A B : Interchange) (a : A.Word) (b : B.Word),
    Delivery (fun m => mixedDiv A B I m a b) (fun m => Spec.Division A B I m a b)
  fused : ∀ (A B C : Interchange) (a : A.Word) (b : B.Word) (c : C.Word),
    Delivery (fun m => mixedFma A B C I m a b c) (fun m => Spec.Fma A B C I m a b c)
  root : ∀ (A : Interchange) (a : A.Word),
    Delivery (fun m => mixedSqrt A I m a) (fun m => Spec.Sqrt A I m a)
  cast : ∀ (A : Interchange) (a : A.Word),
    Delivery (fun m => convert A I m a) (fun m => Spec.Conversion A I m a)
  source : ∀ kind {w : ℕ} (a : BitVec w), Delivery (fun m => fromBits I m kind a)
    (fun m => Spec.Rounding I m (IntegerKind.value kind a) false)
  integer : ∀ kind w a, Delivery (fun m => toBits I kind w m a)
    (fun m => Spec.ToInteger I kind false m a)
  integerExact : ∀ kind w a, Delivery (fun m => toBitsExact I kind w m a)
    (fun m => Spec.ToInteger I kind true m a)
  integral : ∀ a, Delivery (fun m => roundToIntegral I m a)
    (fun m => Spec.IntegralRounding I false m a)
  integralExact : ∀ a, Delivery (fun m => roundToIntegralExact I m a)
    (fun m => Spec.IntegralRounding I true m a)
  rem : ∀ a b, Delivery (fun _ => remainder I a b) (fun _ => Spec.Remainder I a b)
  scale : ∀ a n, Delivery (fun m => scaleBInt32 I m a n) (fun m => Spec.ScaleB I I m a n.toInt)
  exponent : ∀ a, Delivery (fun _ => logBInt I a) (fun _ => Spec.LogBInt I a)
  exponentFloat : ∀ a, Delivery (fun _ => logBFloat I a) (fun _ => Spec.LogBFloat I a)

theorem arithmetic (I : Interchange) [I.Valid] [I.IntegralRange] (h : I = fp32 ∨ I = fp64) :
    Arithmetic I where
  basic op a b := deliver fun m => binary_spec I op m a b
  mixed A B op a b := deliver fun m => mixedBinary_spec A B I op m a b
  quotient A B a b := deliver fun m => mixedDiv_spec A B I m a b
  fused A B C a b c := deliver fun m => mixedFma_spec A B C I m a b c
  root A a := deliver fun m => mixedSqrt_spec A I m a
  cast A a := deliver fun m => convert_spec A I m a
  source kind _ a := deliver fun m => (fromBits_iff I m kind a _).mpr rfl
  integer kind w a := deliver fun m => toBits_spec I kind w m a
  integerExact kind w a := deliver fun m => toBitsExact_spec I kind w m a
  integral a := deliver fun m => roundToIntegral_spec I m a
  integralExact a := deliver fun m => roundToIntegralExact_spec I m a
  rem a b := deliver fun _ => remainder_spec I a b
  scale a n := deliver fun m => scaleBInt32_spec I m a n
  exponent a := deliver fun _ => logBInt_spec I h a
  exponentFloat a := deliver fun _ => logBFloat_spec I h a

open Text Hex

/-- Text inputs distinguish rejection from a successfully delivered
exceptional word. Results of successful parses have local flags. -/
structure TextResults (I : Interchange) [I.Valid] : Prop where
  decimal : ∀ m s r, parseDecimal I m s = some r ↔
    ∃ sign t, DecimalGrammar s sign t ∧ t.Delivers I m sign r
  hex : ∀ m s r, parseHex I m s = some r ↔
    ∃ sign t, HexGrammar s sign t ∧ t.Delivers I m sign r
  decimalFinite : ∀ m n w q, (Datum.decode I w).toRat? = some q →
    let d := roundSignificantDecimal m (n - 1) q
    let r := formatDecimal I m n w
    DecimalGrammar r.value (I.negative w) (.finite d.coefficient d.scale) ∧
    ∀ e, r.flags e = true ↔ e = .inexact ∧
      decimalRational (I.negative w) d.coefficient d.scale ≠ q
  decimalSpecial : ∀ m n w, ¬ I.IsFinite w →
    formatDecimal I m n w = Result.pure (renderSpecialString (I.negative w) (special I w))
  hexFinite : ∀ m n w, I.IsFinite w →
    let r := formatHex I m n w
    let p := places I n
    let k := (Hex.select I w p m).1
    let e := leading I w - 4 * p
    HexGrammar r.value (I.negative w) (.finite k.natAbs e) ∧
    ∀ f, r.flags f = true ↔ f = .inexact ∧ (k : ℝ) * 2 ^ e ≠ I.value w
  hexSpecial : ∀ m n w readMode, ¬ I.IsFinite w →
    (formatHex I m n w).flags = Flags.empty ∧
    parseHex I readMode (formatHex I m n w).value = some (convert I I readMode w)

theorem textResults (I : Interchange) [I.Valid] : TextResults I where
  decimal := parseDecimal_iff I
  hex := parseHex_iff I
  decimalFinite m n w q h := by
    obtain ⟨hg,_,he⟩ := formatDecimal_finite_spec I m n w q h
    exact ⟨hg,fun e => by rw [he]; simp⟩
  decimalSpecial m n w h := by
    let d := Datum.decode I w
    have hw : w = d.encode := (Datum.encode_decode I w).symm
    rw [hw] at h ⊢
    unfold special
    rw [Datum.decode_encode, Datum.encode, Fields.negative_pack]
    change formatDecimal I m n d.encode = _
    revert h
    cases d <;> intro h
    case infinity s => exact formatDecimal_infinity m n s
    case quietNaN s f hn hq => exact formatDecimal_quietNaN m n s f hn hq
    case signalingNaN s f hn hs => exact formatDecimal_signalingNaN m n s f hn hs
    all_goals exfalso; apply h; rw [← isFinite_spec]; simp [isFinite, Datum.isFinite]
  hexFinite m n w h := by
    obtain ⟨hg,_,_,he⟩ := formatHex_finite I m n w h
    exact ⟨hg,he⟩
  hexSpecial m n w readMode h :=
    ⟨(formatHex_special I m n w readMode h).1, formatHex_special_convert I m n w readMode h⟩

/-- Contracts for operations with no rounding-mode input. -/
structure SpecialResults (I : Interchange) [I.Valid] : Prop where
  sign : ∀ w s,
    let d := Datum.decode I w
    copy I w = Result.pure w ∧
    negate I w = Result.pure (d.withSign (!I.negative w)).encode ∧
    abs I w = Result.pure (d.withSign false).encode ∧
    copySign I w s = Result.pure (d.withSign (I.negative s)).encode
  predicate : ∀ p m (J : Interchange) a b,
    let r := Predicate.test p m I J a b
    r.value = p.truth (compareDatum (Datum.decode I a) (Datum.decode J b)) ∧
    ∀ e, r.flags e = true ↔ e = .invalid ∧
      ((isSignaling I a || isSignaling J b) = true ∨
       m = .signaling ∧ (isNaN I a || isNaN J b) = true)
  neighborFlags : ∀ up a, (next I up a).flags .invalid = (Datum.decode I a).isSignaling ∧
    ∀ e, e ≠ .invalid → (next I up a).flags e = false
  neighborNaN : ∀ up a, (Datum.decode I a).isNaN = true →
    Spec.ConvertedNaN I I (Datum.decode I a) (next I up a).value
  neighborInf : ∀ up s,
    if s == up then I.decode? (next I up (Datum.infinity s).encode).value =
        some (if s then -I.format.maxFinite else I.format.maxFinite)
    else Datum.decode I (next I up (Datum.infinity s).encode).value = .infinity s
  neighborZero : ∀ up a q, (Datum.decode I a).toRat? = some q →
    I.decode? (next I up a).value = some 0 → (next I up a).value = (Datum.zero up).encode
  fromZero : ∀ up s, I.decode? (next I up (Datum.zero s).encode).value =
    some (if up then I.format.minSubnormal else -I.format.minSubnormal)
  quiet : ∀ (env : Env) {α : Type} (v : α), env.run (fun _ => Result.pure v) = (v,env)

theorem specials (I : Interchange) [I.Valid] : SpecialResults I where
  sign := sign_words I
  predicate p m := Predicate.result p m I
  neighborFlags := next_flags I
  neighborNaN := next_nan I
  neighborInf := next_infinity I
  neighborZero := next_zero_word I
  fromZero := next_from_zero I
  quiet := Env.run_quiet

structure DefaultHandling (I : Interchange) [I.Valid] [I.IntegralRange] : Prop where
  numeric : Arithmetic I
  text : TextResults I
  special : SpecialResults I
  raised : ∀ (env : Env) (r : Result I.Word) (e : Exception),
    (env.run (fun _ => r)).2.flags e = true ↔ env.flags e = true ∨ r.flags e = true
  isolate : ∀ (env : Env) mask (op : RoundingMode → Result I.Word),
    let r := (env.lowerFlags mask).run op
    let after := r.2.restoreFlags env.saveAllFlags mask
    r.1 = (op env.mode).value ∧ after.mode = env.mode ∧
    (r.2.testFlags mask = true ↔ ∃ e, (op env.mode).flags e = true ∧ mask e = true) ∧
    ∀ e, after.flags e = true ↔ env.flags e = true ∨
      (mask e = false ∧ (op env.mode).flags e = true)

theorem defaultHandling (I : Interchange) [I.Valid] [I.IntegralRange] (h : I = fp32 ∨ I = fp64) :
    DefaultHandling I :=
  ⟨arithmetic I h,textResults I,specials I,fun env r => env.run_indicator (fun _ => r),
   fun env mask op => env.isolated mask op⟩

theorem both : DefaultHandling fp32 ∧ DefaultHandling fp64 :=
  ⟨defaultHandling _ (.inl rfl),defaultHandling _ (.inr rfl)⟩

end Software.Audit
end FP.IEEE
