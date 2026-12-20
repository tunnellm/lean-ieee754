import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Error
import FloatLibNumericalAdapter.Profiles

/-! Neutral provider bindings for FloatLib's pinned nearest-even operations.
The native site uses FloatLib's closed maxFinite bound. Relative and exact
profiles add their own evidence without changing the stored operation. -/
noncomputable section
namespace NumericalAdapters.FloatLibBackend.Bindings
open FloatLib.Floats.Formats.BinaryInterchange NumericalAdapters.Providers

def binary (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (op : BinaryOp) :
    Binary (finiteDecode fmt) where
  model := binaryModel fmt op
  guard := fun i => Site fmt op i.1 i.2
  run := fun a => execute op a.1 a.2
  realizes := fun _ _ h g => binary_realizes fmt hfmt op h.1 h.2 g

def add (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) := binary fmt hfmt .add
def sub (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) := binary fmt hfmt .sub
def mul (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) := binary fmt hfmt .mul
def div (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) := binary fmt hfmt .div

def sqrt (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) : Unary (finiteDecode fmt) where
  model := Sqrt.model fmt
  guard := fun x => 0 ≤ x
  run := Model.sqrt
  realizes := fun _ _ h g => Sqrt.realizes fmt hfmt h g

def fma (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) : Ternary (finiteDecode fmt) where
  model := FMA.model fmt
  guard := fun i => |Spec.fma i| ≤ Model.toReal (Model.posMaxFinite fmt)
  run := fun a => FMA.run a.1 a.2.1 a.2.2
  realizes := fun _ _ h g => FMA.realizes fmt hfmt h.1 h.2.1 h.2.2 g

def relative {A S W : Type*} {rep : S → A → Prop} {decode : W → Option ℝ}
    (p : Binding rep decode) (fmt : FloatFormat) (spec : A → ℝ) : Binding rep decode :=
  p.restrict (fun x => p.guard x ∧ Strong fmt (spec x)) (fun _ h => h.1)

def exact {A S W : Type*} {rep : S → A → Prop} {decode : W → Option ℝ}
    (p : Binding rep decode) (fmt : FloatFormat) (spec : A → ℝ) : Binding rep decode :=
  p.restrict (fun x => p.guard x ∧ Representable fmt (spec x)) (fun _ h => h.1)

theorem mixed_law {A S W : Type*} {rep : S → A → Prop} {decode : W → Option ℝ}
    (p : Binding rep decode) (fmt : FloatFormat) (spec : A → ℝ)
    (hmodel : ∀ x, p.model x = Model.roundAt fmt (spec x)) :
    Profiles.MixedProfile spec p.model p.guard (fun _ => Model.unitRoundoffAt fmt)
      (fun _ => Model.underflowErrorAt fmt) := by
  constructor
  intro x _
  rw [hmodel x]
  exact round_mixed fmt _

theorem relative_law {A S W : Type*} {rep : S → A → Prop} {decode : W → Option ℝ}
    (p : Binding rep decode) (fmt : FloatFormat) (spec : A → ℝ)
    (hmodel : ∀ x, p.model x = Model.roundAt fmt (spec x)) :
    Profiles.RelativeProfile spec (relative p fmt spec).model (relative p fmt spec).guard
      (fun _ => Model.unitRoundoffAt fmt) := by
  constructor
  intro x hg
  change Error.RelativeError (Model.unitRoundoffAt fmt) (spec x) (p.model x)
  rw [hmodel x]
  exact round_strong fmt hg.2

theorem exact_law {A S W : Type*} {rep : S → A → Prop} {decode : W → Option ℝ}
    (p : Binding rep decode) (fmt : FloatFormat) (spec : A → ℝ)
    (hmodel : ∀ x, p.model x = Model.roundAt fmt (spec x)) :
    Profiles.ExactProfile spec (exact p fmt spec).model (exact p fmt spec).guard := by
  constructor
  intro x hg
  change p.model x = spec x
  rw [hmodel x]
  exact round_exact fmt hg.2

/-- Nearest-even conversion. The destination supplies both the range and error budget. -/
def convert (src dst : FloatFormat) (hdst : dst.isIEEE = true) :
    Cast (finiteDecode src) (finiteDecode dst) where
  model := Model.roundAt dst
  guard := fun x => |x| ≤ Model.toReal (Model.posMaxFinite dst)
  run := Model.cast src dst
  realizes := by
    intro a x ha hu
    obtain ⟨hf,hv⟩ := finiteDecode_some ha
    have hfin := Model.isFinite_cast_of_abs_toReal_le_posMaxFinite a hdst hf
      (by simpa only [hv] using hu)
    have hr := Model.cast_eq_roundAt_of_isIEEE_destination hdst a hf hfin
    simp only [finiteDecode,hfin,ite_true,hr,hv]

theorem convert_mixed (src dst : FloatFormat) (hdst : dst.isIEEE = true) :
    Profiles.MixedProfile id (convert src dst hdst).model (convert src dst hdst).guard
      (fun _ => Model.unitRoundoffAt dst) (fun _ => Model.underflowErrorAt dst) :=
  mixed_law (convert src dst hdst) dst id (fun _ => rfl)

theorem convert_relative (src dst : FloatFormat) (hdst : dst.isIEEE = true) :
    Profiles.RelativeProfile id (relative (convert src dst hdst) dst id).model
      (relative (convert src dst hdst) dst id).guard (fun _ => Model.unitRoundoffAt dst) :=
  relative_law (convert src dst hdst) dst id (fun _ => rfl)

theorem convert_exact (src dst : FloatFormat) (hdst : dst.isIEEE = true) :
    Profiles.ExactProfile id (exact (convert src dst hdst) dst id).model
      (exact (convert src dst hdst) dst id).guard :=
  exact_law (convert src dst hdst) dst id (fun _ => rfl)

theorem add_mixed (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.MixedProfile Spec.add (add fmt hfmt).model (add fmt hfmt).guard (fun _ => Model.unitRoundoffAt fmt) (fun _ => Model.underflowErrorAt fmt) :=
  mixed_law (add fmt hfmt) fmt Spec.add (fun _ => rfl)

theorem add_relative (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.RelativeProfile Spec.add (relative (add fmt hfmt) fmt Spec.add).model (relative (add fmt hfmt) fmt Spec.add).guard (fun _ => Model.unitRoundoffAt fmt) :=
  relative_law (add fmt hfmt) fmt Spec.add (fun _ => rfl)

theorem add_exact (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.ExactProfile Spec.add (exact (add fmt hfmt) fmt Spec.add).model (exact (add fmt hfmt) fmt Spec.add).guard :=
  exact_law (add fmt hfmt) fmt Spec.add (fun _ => rfl)

theorem sub_mixed (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.MixedProfile Spec.sub (sub fmt hfmt).model (sub fmt hfmt).guard (fun _ => Model.unitRoundoffAt fmt) (fun _ => Model.underflowErrorAt fmt) :=
  mixed_law (sub fmt hfmt) fmt Spec.sub (fun _ => rfl)

theorem sub_relative (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.RelativeProfile Spec.sub (relative (sub fmt hfmt) fmt Spec.sub).model (relative (sub fmt hfmt) fmt Spec.sub).guard (fun _ => Model.unitRoundoffAt fmt) :=
  relative_law (sub fmt hfmt) fmt Spec.sub (fun _ => rfl)

theorem sub_exact (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.ExactProfile Spec.sub (exact (sub fmt hfmt) fmt Spec.sub).model (exact (sub fmt hfmt) fmt Spec.sub).guard :=
  exact_law (sub fmt hfmt) fmt Spec.sub (fun _ => rfl)

theorem mul_mixed (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.MixedProfile Spec.mul (mul fmt hfmt).model (mul fmt hfmt).guard (fun _ => Model.unitRoundoffAt fmt) (fun _ => Model.underflowErrorAt fmt) :=
  mixed_law (mul fmt hfmt) fmt Spec.mul (fun _ => rfl)

theorem mul_relative (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.RelativeProfile Spec.mul (relative (mul fmt hfmt) fmt Spec.mul).model (relative (mul fmt hfmt) fmt Spec.mul).guard (fun _ => Model.unitRoundoffAt fmt) :=
  relative_law (mul fmt hfmt) fmt Spec.mul (fun _ => rfl)

theorem mul_exact (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.ExactProfile Spec.mul (exact (mul fmt hfmt) fmt Spec.mul).model (exact (mul fmt hfmt) fmt Spec.mul).guard :=
  exact_law (mul fmt hfmt) fmt Spec.mul (fun _ => rfl)

theorem div_mixed (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.MixedProfile Spec.div (div fmt hfmt).model (div fmt hfmt).guard (fun _ => Model.unitRoundoffAt fmt) (fun _ => Model.underflowErrorAt fmt) :=
  mixed_law (div fmt hfmt) fmt Spec.div (fun _ => rfl)

theorem div_relative (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.RelativeProfile Spec.div (relative (div fmt hfmt) fmt Spec.div).model (relative (div fmt hfmt) fmt Spec.div).guard (fun _ => Model.unitRoundoffAt fmt) :=
  relative_law (div fmt hfmt) fmt Spec.div (fun _ => rfl)

theorem div_exact (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.ExactProfile Spec.div (exact (div fmt hfmt) fmt Spec.div).model (exact (div fmt hfmt) fmt Spec.div).guard :=
  exact_law (div fmt hfmt) fmt Spec.div (fun _ => rfl)

theorem sqrt_mixed (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.MixedProfile Spec.sqrt (sqrt fmt hfmt).model (sqrt fmt hfmt).guard (fun _ => Model.unitRoundoffAt fmt) (fun _ => Model.underflowErrorAt fmt) :=
  mixed_law (sqrt fmt hfmt) fmt Spec.sqrt (fun _ => rfl)

theorem sqrt_relative (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.RelativeProfile Spec.sqrt (relative (sqrt fmt hfmt) fmt Spec.sqrt).model (relative (sqrt fmt hfmt) fmt Spec.sqrt).guard (fun _ => Model.unitRoundoffAt fmt) :=
  relative_law (sqrt fmt hfmt) fmt Spec.sqrt (fun _ => rfl)

theorem sqrt_exact (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.ExactProfile Spec.sqrt (exact (sqrt fmt hfmt) fmt Spec.sqrt).model (exact (sqrt fmt hfmt) fmt Spec.sqrt).guard :=
  exact_law (sqrt fmt hfmt) fmt Spec.sqrt (fun _ => rfl)

theorem fma_mixed (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.MixedProfile Spec.fma (fma fmt hfmt).model (fma fmt hfmt).guard (fun _ => Model.unitRoundoffAt fmt) (fun _ => Model.underflowErrorAt fmt) :=
  mixed_law (fma fmt hfmt) fmt Spec.fma (fun _ => rfl)

theorem fma_relative (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.RelativeProfile Spec.fma (relative (fma fmt hfmt) fmt Spec.fma).model (relative (fma fmt hfmt) fmt Spec.fma).guard (fun _ => Model.unitRoundoffAt fmt) :=
  relative_law (fma fmt hfmt) fmt Spec.fma (fun _ => rfl)

theorem fma_exact (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    Profiles.ExactProfile Spec.fma (exact (fma fmt hfmt) fmt Spec.fma).model (exact (fma fmt hfmt) fmt Spec.fma).guard :=
  exact_law (fma fmt hfmt) fmt Spec.fma (fun _ => rfl)

end NumericalAdapters.FloatLibBackend.Bindings
