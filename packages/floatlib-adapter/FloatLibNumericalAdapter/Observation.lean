import FloatLibNumericalAdapter.Decode
import NumericalAdapters.ReportedOp
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SqrtSemantics
import FloatLib.Floats.Formats.BinaryInterchange.Status.Proof
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Proof

/-! Read the pinned FloatLib model without discarding signed zero, NaN
diagnostics or the five flags stored alongside a result. -/
namespace NumericalAdapters.FloatLibBackend.Rich
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib

variable {F : FloatFormat}

def bits (F : FloatFormat) : Observation.Encoding (Model F) F.ExecWord :=
  ⟨Model.toBits, Model.ofBits, fun _ => rfl⟩

theorem raw (F : FloatFormat) : (bits F).Agrees Model.bits := fun _ => rfl

def flag : Signal → Numerics.IEEEException
  | .invalid => .invalid
  | .divideByZero => .divideByZero
  | .overflow => .overflow
  | .underflow => .underflow
  | .inexact => .inexact

def report (s : Numerics.IEEEStatus) : FlagSet := fun e => s.isSet (flag e)

theorem report_union (s t : Numerics.IEEEStatus) :
    report (s.union t) = FlagSet.union (report s) (report t) := by
  funext e
  cases e <;> rfl

theorem report_injective : Function.Injective report := by
  intro s t h
  have hi := congrFun h .invalid
  have hd := congrFun h .divideByZero
  have ho := congrFun h .overflow
  have hu := congrFun h .underflow
  have hx := congrFun h .inexact
  cases s
  cases t
  congr

noncomputable section

def words (F : FloatFormat) : WordSpec (Model F) ℕ where
  category x := if Model.isNaN x then .nan else if Model.isInf x then .infinity
    else if Model.isZero x then .zero else if Model.isSubnormal x then .subnormal else .normal
  negative := Model.signBit
  kind x := if Model.isNaN x then some (Model.isSNaN x) else none
  payload x := if Model.isNaN x then some (Model.nanPayload x) else none
  value := Model.toReal

def read (x : Model F) : Observation ℕ :=
  if Model.isFinite x then
    if Model.isZero x then .zero (Model.signBit x)
    else if Model.isSubnormal x then .subnormal (Model.toReal x)
    else .normal (Model.toReal x)
  else if Model.isNaN x then .nan (Model.signBit x) (Model.isSNaN x) (Model.nanPayload x)
  else .infinity (Model.signBit x)

def reader (F : FloatFormat) : Observation.Reader (Model F) ℕ (finiteDecode F) where
  read := read
  agrees x := by
    unfold read finiteDecode
    split_ifs with hf hz <;> try rfl
    rw [Model.toReal_eq_zero_of_isZero x hz]
    rfl

private theorem finite_sign (x : Model F) (hf : Model.isFinite x)
    (hz : ¬ Model.isZero x) : Model.toReal x < 0 ↔ Model.signBit x = true := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨d, hd⟩ := Model.exists_toDyadic?_of_isFinite hf
    have hs := (Model.sign_eq_signBit_of_toDyadic?_some hd).trans (Bool.eq_false_iff.mpr hn)
    rw [Model.toReal_eq, hd] at h
    simp only [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand, hs,
      Bool.false_eq_true, ite_false] at h
    exact (not_lt_of_ge (mul_nonneg (Nat.cast_nonneg d.significand)
      (Floats.Formats.Flocq.bpow.pos Numerics.binaryRadix d.exponent).le)) h
  · intro hs
    by_contra! h
    have := (Model.isZero_or_signBit_eq_false_of_toReal_nonneg x hf h).resolve_left hz
    exact Bool.noConfusion (hs.symm.trans this)

theorem conforms (F : FloatFormat) : (reader F).Conforms (words F) := by
  constructor
  · intro x
    by_cases hf : Model.isFinite x
    · simp [reader, read, words, hf, Model.isNaN_eq_false_of_isFinite_eq_true x hf,
        Model.isInf_eq_false_of_isFinite_eq_true x hf]
      split_ifs <;> rfl
    · by_cases hn : Model.isNaN x
      · simp [reader, read, words, hf, hn, Observation.classify]
      have hi : Model.isInf x = true := by
        by_contra h
        exact hf (Model.isFinite_eq_true_of_isNaN_eq_false_of_isInf_eq_false x
          (Bool.eq_false_iff.mpr hn) (Bool.eq_false_iff.mpr h))
      simp [reader, read, words, hf, hn, hi, Observation.classify]
  · intro x
    simp only [reader, read, words]
    split_ifs with hf hz <;> first | rfl | exact finite_sign x hf hz
  · intro x
    by_cases hf : Model.isFinite x
    · simp [reader, read, words, hf, Model.isNaN_eq_false_of_isFinite_eq_true x hf]
      split_ifs <;> rfl
    · simp only [reader, read, words, ite_eq_right hf]
      split <;> rfl
  · intro x
    by_cases hf : Model.isFinite x
    · simp [reader, read, words, hf, Model.isNaN_eq_false_of_isFinite_eq_true x hf]
      split_ifs <;> rfl
    · simp only [reader, read, words, ite_eq_right hf]
      split <;> rfl
  · intro x
    simp only [reader, read, words]
    by_cases hn : Model.isNaN x
    · simp [hn]
    by_cases hi : Model.isInf x
    · simp [hn, hi]
    have hf := Model.isFinite_eq_true_of_isNaN_eq_false_of_isInf_eq_false x
      (Bool.eq_false_iff.mpr hn) (Bool.eq_false_iff.mpr hi)
    simp [hn, hi, hf]
    split_ifs <;> simp [Observation.toReal?]

end
end NumericalAdapters.FloatLibBackend.Rich
