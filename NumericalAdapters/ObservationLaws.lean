import NumericalAdapters.Observation

/-! Independent reference laws for rich observations. A supplier can prove
each law against its representation or operation specification. The finite
projection needs only the reference class and the values of normal and
subnormal words. NaN selection, quieting and payload transformation describe
separate parts of an operation. -/

namespace NumericalAdapters.Observation

inductive Class where
  | zero | subnormal | normal | infinity | nan
  deriving DecidableEq

variable {W P Q : Type*}

def classify : Observation P → Class
  | .zero _ => .zero
  | .subnormal _ => .subnormal
  | .normal _ => .normal
  | .infinity _ => .infinity
  | .nan .. => .nan

/-- Normal and subnormal observations carry a signed real value. Zero,
infinity and NaN carry their signs explicitly. -/
def Negative : Observation P → Prop
  | .zero s | .infinity s | .nan s _ _ => s = true
  | .normal x | .subnormal x => x < 0

def Classifies (read : W → Observation P) (category : W → Class) : Prop :=
  ∀ w, (read w).classify = category w

def SignAgrees (read : W → Observation P) (negative : W → Bool) : Prop :=
  ∀ w, (read w).Negative ↔ negative w = true

variable {read : W → Observation P} {category : W → Class} {negative : W → Bool}

theorem Classifies.signedZero_iff (hc : Classifies read category)
    (hs : SignAgrees read negative) (w : W) (s : Bool) :
    read w = .zero s ↔ category w = .zero ∧ negative w = s := by
  have hclass := (hc w).symm
  have hsign := hs w
  cases h : read w <;> simp_all [classify, Negative]

theorem Classifies.infinity_iff (hc : Classifies read category)
    (hs : SignAgrees read negative) (w : W) (s : Bool) :
    read w = .infinity s ↔ category w = .infinity ∧ negative w = s := by
  have hclass := (hc w).symm
  have hsign := hs w
  cases h : read w <;> simp_all [classify, Negative]

/-- The real part of a reference representation. The value function is
consulted only for normal and subnormal words. -/
def finiteDecode (category : W → Class) (value : W → ℝ) (w : W) : Option ℝ :=
  match category w with
  | .zero => some 0
  | .normal | .subnormal => some (value w)
  | .infinity | .nan => none

def FiniteValuesAgree (read : W → Observation P) (category : W → Class)
    (value : W → ℝ) : Prop :=
  ∀ w, category w = .normal ∨ category w = .subnormal → (read w).toReal? = some (value w)

theorem Classifies.finiteProjection {value : W → ℝ} (hc : Classifies read category)
    (hv : FiniteValuesAgree read category value) :
    DecodeProjection (finiteDecode category value) toReal? read := by
  constructor
  intro w
  rw [finiteDecode, ← hc w]
  cases h : read w with
  | zero | infinity | nan => rfl
  | normal =>
    simpa [h, classify] using hv w (Or.inl (by simpa [h, classify] using (hc w).symm))
  | subnormal =>
    simpa [h, classify] using hv w (Or.inr (by simpa [h, classify] using (hc w).symm))

/-- Use the existing reader interface with a decoder specified independently
of the readback. -/
def Reader.ofLaws {value : W → ℝ} {decode : W → Option ℝ}
    (hc : Classifies read category) (hv : FiniteValuesAgree read category value)
    (hd : ∀ w, finiteDecode category value w = decode w) : Reader W P decode :=
  ⟨read, fun w => ((hc.finiteProjection hv).decoding w).trans (hd w)⟩

/-- Correspondence to prescribed raw encodings. An invertible encoding can
still assign the wrong raw representation to a word. -/
def Encoding.Agrees {Bits : Type*} (encoding : Encoding W Bits) (raw : W → Bits) : Prop :=
  ∀ w, encoding.encode w = raw w

theorem Encoding.Agrees.recover {Bits : Type*} {encoding : Encoding W Bits} {raw : W → Bits}
    (h : encoding.Agrees raw) (w : W) : encoding.recover (raw w) = w := by
  rw [← h w]
  exact encoding.exact w

theorem Encoding.Agrees.eq_iff {Bits : Type*} {encoding : Encoding W Bits} {raw : W → Bits}
    (h : encoding.Agrees raw) {a b : W} : raw a = raw b ↔ a = b := by
  rw [← h a, ← h b]
  exact encoding.eq_iff

structure NaNData (P : Type*) where
  negative : Bool
  signaling : Bool
  payload : P

def nan? : Observation P → Option (NaNData P)
  | .nan s k p => some ⟨s, k, p⟩
  | _ => none

def signaling? (view : Observation P) : Option Bool := view.nan?.map (·.signaling)

def payload? (view : Observation P) : Option P := view.nan?.map (·.payload)

/-- Some true denotes a signaling NaN, some false a quiet NaN, and none a
non-NaN word. -/
def NaNKindAgrees (read : W → Observation P) (kind : W → Option Bool) : Prop :=
  ∀ w, (read w).signaling? = kind w

def NaNPayloadAgrees (read : W → Observation P) (payload : W → Option P) : Prop :=
  ∀ w, (read w).payload? = payload w

section Selection
variable {A S : Type*}

/-- A selection policy that examines reference NaN descriptors in operand
order and returns the first signaling operand, or the first quiet operand
when there are no signaling operands. -/
def firstSignalingElseQuiet (describe : A → Option (NaNData P)) (operands : List A) :
    Option A :=
  (operands.find? (fun a => ((describe a).map (·.signaling)).getD false)).or
    (operands.find? (fun a => (describe a).isSome))

/-- The characterization preserves the prefix and suffix around the selected
operand, including when operands repeat. -/
theorem firstSignalingElseQuiet_eq_some_iff
    (describe : A → Option (NaNData P)) {operands : List A} {a : A} :
    let signals := fun a => ((describe a).map (·.signaling)).getD false
    firstSignalingElseQuiet describe operands = some a ↔
      (signals a ∧ ∃ before after, operands = before ++ a :: after ∧
        ∀ x ∈ before, !(signals x)) ∨
      ((∀ x ∈ operands, ¬ signals x) ∧ (describe a).isSome ∧
        ∃ before after, operands = before ++ a :: after ∧ ∀ x ∈ before, (describe x).isNone) := by
  dsimp only
  simp only [firstSignalingElseQuiet, Option.or_eq_some_iff, List.find?_eq_some_iff_append,
    List.find?_eq_none, Option.not_isSome]

theorem firstSignalingElseQuiet_eq_none_iff
    (describe : A → Option (NaNData P)) (operands : List A) :
    firstSignalingElseQuiet describe operands = none ↔ ∀ a ∈ operands, describe a = none := by
  simp only [firstSignalingElseQuiet, Option.or_eq_none_iff, List.find?_eq_none,
    Option.not_isSome_iff_eq_none]
  exact ⟨And.right, fun h => ⟨fun a ha => by simp [h a ha], h⟩⟩

/-- Compare a supplier's choice against the stated policy on the supplied
operand list. Choosing a default result when the policy returns none is a
separate operation rule. -/
def SelectsNaNOn (choose : S → Option A) (operands : S → List A)
    (policy : List A → Option A) (guard : S → Prop) : Prop :=
  ∀ s, guard s → choose s = policy (operands s)

end Selection

section Propagation
variable {S : Type*}

/-- Quieting constrains the result kind for a selected NaN. -/
def QuietsNaNOn (selected : S → Option (NaNData P)) (result : S → Observation Q)
    (guard : S → Prop) : Prop :=
  ∀ s, guard s → ∀ n, selected s = some n → (result s).signaling? = some false

/-- The payload policy may preserve, truncate, extend or replace a selected
payload. The supplier states the transformation explicitly. -/
def TransformsPayloadOn (selected : S → Option (NaNData P)) (result : S → Observation Q)
    (transform : P → Q) (guard : S → Prop) : Prop :=
  ∀ s, guard s → ∀ n, selected s = some n → (result s).payload? = some (transform n.payload)

theorem QuietsNaNOn.result {selected : S → Option (NaNData P)} {result : S → Observation Q}
    {transform : P → Q} {guard : S → Prop} (hq : QuietsNaNOn selected result guard)
    (hp : TransformsPayloadOn selected result transform guard)
    {s : S} (hg : guard s) {n : NaNData P} (hn : selected s = some n) {sign : Bool}
    (hs : (result s).Negative ↔ sign = true) :
    result s = .nan sign false (transform n.payload) := by
  have hkind := hq s hg n hn
  have hpayload := hp s hg n hn
  cases h : result s <;> simp_all [signaling?, payload?, nan?, Negative]

/-- Transfer the full quiet result from the reference choice to execution
using each supplier law at the same guarded site. -/
theorem SelectsNaNOn.result {A : Type*} {choose : S → Option A} {operands : S → List A}
    {policy : List A → Option A} {guard : S → Prop} (hc : SelectsNaNOn choose operands policy guard)
    {describe : A → Option (NaNData P)} {result : S → Observation Q} {transform : P → Q}
    (hq : QuietsNaNOn (fun s => (choose s).bind describe) result guard)
    (hp : TransformsPayloadOn (fun s => (choose s).bind describe) result transform guard)
    {s : S} (hg : guard s) {n : NaNData P} (hn : (policy (operands s)).bind describe = some n)
    {sign : Bool} (hs : (result s).Negative ↔ sign = true) :
    result s = .nan sign false (transform n.payload) :=
  hq.result hp hg (by rw [hc s hg]; exact hn) hs

end Propagation
end NumericalAdapters.Observation
