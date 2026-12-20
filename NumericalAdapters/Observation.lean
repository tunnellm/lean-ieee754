import NumericalAdapters.Outcomes

/-! An observation keeps the class and sign of zero separate from its real
projection. Payload support and recovery of stored encodings require evidence
in addition to classification. -/
namespace NumericalAdapters

inductive Observation (P : Type*) where
  | zero (negative : Bool)
  | normal (value : ℝ)
  | subnormal (value : ℝ)
  | infinity (negative : Bool)
  | nan (negative signaling : Bool) (payload : P)

namespace Observation
variable {P Q W : Type*}

def toReal? : Observation P → Option ℝ
  | .zero _ => some 0
  | .normal x | .subnormal x => some x
  | .infinity _ | .nan .. => none

def mapPayload (f : P → Q) : Observation P → Observation Q
  | .zero s => .zero s
  | .normal x => .normal x
  | .subnormal x => .subnormal x
  | .infinity s => .infinity s
  | .nan s k p => .nan s k (f p)

@[simp] theorem map_toReal (f : P → Q) (v : Observation P) :
    (v.mapPayload f).toReal? = v.toReal? := by cases v <;> rfl

theorem nan_eq {s k s' k' : Bool} {p q : P} :
    nan s k p = nan s' k' q ↔ s = s' ∧ k = k' ∧ p = q := by simp

/-- Class-only observation deliberately discards payload information. -/
def erase (v : Observation P) : Observation Unit := v.mapPayload (fun _ => ())

theorem payload_loss (s k : Bool) {p q : P} (hne : p ≠ q) :
    (nan s k p).erase = (nan s k q).erase ∧ nan s k p ≠ nan s k q :=
  ⟨rfl, fun h => hne (nan_eq.mp h).2.2⟩

/-- The backend must prove correspondence to the existing value decoder.
A supplier without payloads can use Unit. -/
structure Reader (W P : Type*) (decode : W → Option ℝ) where
  read : W → Observation P
  agrees : ∀ w, (read w).toReal? = decode w

variable {decode : W → Option ℝ}

theorem Reader.project (r : Reader W P decode) : DecodeProjection decode toReal? r.read :=
  ⟨r.agrees⟩

def Reader.map (r : Reader W P decode) (f : P → Q) : Reader W Q decode :=
  ⟨fun w => (r.read w).mapPayload f, fun w => (map_toReal _ _).trans (r.agrees w)⟩

/-- Payload-sensitive claims require a recoverable payload mapping. -/
structure PayloadCodec (Raw P : Type*) where
  observe : Raw → P
  recover : P → Raw
  exact : Function.LeftInverse recover observe

theorem PayloadCodec.injective {Raw : Type*} (c : PayloadCodec Raw P) :
    Function.Injective c.observe := c.exact.injective

/-- Raw equality can be transported through an independently proved encoding. -/
structure Encoding (W Bits : Type*) where
  encode : W → Bits
  recover : Bits → W
  exact : Function.LeftInverse recover encode

theorem Encoding.eq_iff {Bits : Type*} (e : Encoding W Bits) {a b : W} :
    e.encode a = e.encode b ↔ a = b := e.exact.injective.eq_iff

end Observation
end NumericalAdapters
