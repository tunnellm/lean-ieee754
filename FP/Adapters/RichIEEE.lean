import FP.Adapters.EventLog
import FP.IEEE.Projection
import NumericalAdapters.Rich

/-! Observe FP interchange words and the flags of the underlying software
execution. The reader preserves NaN sign, signaling status and payload. It
retains signed zeros even though the finite projection identifies them. -/

namespace FP.Adapters.RichIEEE
open FP.IEEE Interchange NumericalAdapters

/-- Interpret a datum as a rich observation. NaN payloads exclude the quiet bit,
which is represented separately by the signaling indicator. -/
def ofDatum {I : Interchange} : Datum I →
    Observation (BitVec (I.format.fractionBits - 1))
  | .zero s => .zero s
  | d@(.subnormal ..) => .subnormal (d.fields.rationalValue : ℝ)
  | d@(.normal ..) => .normal (d.fields.rationalValue : ℝ)
  | .infinity s => .infinity s
  | .quietNaN s f .. => .nan s false (I.payload f)
  | .signalingNaN s f .. => .nan s true (I.payload f)

theorem ofDatum_toReal {I : Interchange} (d : Datum I) :
    (ofDatum d).toReal? = d.toRat?.map (fun q : ℚ => (q : ℝ)) := by
  cases d <;> simp [ofDatum, Observation.toReal?, Datum.toRat?, Datum.isFinite,
    Datum.fields, Fields.rationalValue]

/-- The rich reader agrees with the original finite decoder on every word. -/
def reader (I : Interchange) [I.Valid] :
    Observation.Reader I.Word (BitVec (I.format.fractionBits - 1)) I.decode? where
  read w := ofDatum (Datum.decode I w)
  agrees w := (ofDatum_toReal _).trans (Datum.toRat?_decode I w)

/-- Expose the lossless datum behind the reader, with recovery of the raw word. -/
def encoding (I : Interchange) : Observation.Encoding I.Word (Datum I) where
  encode := Datum.decode I
  recover := Datum.encode
  exact := Datum.encode_decode I

@[simp] theorem encoding_roundtrip (I : Interchange) (w : I.Word) :
    (encoding I).recover ((encoding I).encode w) = w := (encoding I).exact w

@[simp] theorem encoding_datum_roundtrip (I : Interchange) [I.Valid] (d : Datum I) :
    (encoding I).encode ((encoding I).recover d) = d := Datum.decode_encode d

/-- Execute the supplied FP operation once. The stored word and all five
operation-local flags come from the same result. -/
def operation (I : Interchange) [I.Valid] {S : Type*} (f : S → Result I.Word) :
    RichOp S I.Word (BitVec (I.format.fractionBits - 1)) I.decode? where
  run s :=
    let r := f s
    (r.value, some (EventLog.observe r.flags))
  reader := reader I

variable (I : Interchange) [I.Valid] {S : Type*}

@[simp] theorem operation_word (f : S → Result I.Word) (s : S) :
    ((operation I f).apply s).word = (f s).value := rfl

@[simp] theorem operation_observed (f : S → Result I.Word) (s : S) :
    ((operation I f).apply s).observed = ofDatum ((encoding I).encode (f s).value) := rfl

@[simp] theorem operation_finite (f : S → Result I.Word) (s : S) :
    (operation I f).finiteOnly s = I.decode? (f s).value := (operation I f).projection s

/-- The report agrees flag by flag, including for nonfinite results. -/
@[simp] theorem operation_flag (f : S → Result I.Word) (s : S) (e : IEEE.Exception) :
    (((operation I f).apply s).flags.map (· (EventLog.signal e))) = some ((f s).flags e) := by
  simp [operation, RichOp.apply, EventLog.observe]

@[simp] theorem operation_restore (f : S → Result I.Word) (s : S) :
    ((operation I f).apply s).flags.map EventLog.restore = some (f s).flags := by
  simp [operation, RichOp.apply]

/-- A continuation consumes the original word and accumulates the local flags
with the same sticky union as `Result.bind`. -/
theorem operation_bind (f : S → Result I.Word) (g : I.Word → Result I.Word) (s : S) :
    (((operation I f).thenOp (operation I g)).apply s) =
      (operation I (fun s => (f s).bind g)).apply s := rfl

/-- With the incoming environment's flags, observation agrees with `Env.run`
at the environment's rounding mode. -/
theorem operation_env (env : Env) (f : RoundingMode → Result I.Word) :
    let r := (operation I f).apply env.mode
    let t := env.run f
    { r with flags := FlagSet.combine (some (EventLog.observe env.flags)) r.flags } =
      ⟨t.1, (reader I).read t.1, some (EventLog.observe t.2.flags)⟩ := rfl

end FP.Adapters.RichIEEE
