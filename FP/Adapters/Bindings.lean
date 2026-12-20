import FP.IEEE.Software.Conversion
import FP.Adapters.Backend
import NumericalAdapters.Providers

/-! Individually requested FP nearest-even operation bindings. These call the
existing IEEE software operations and project their finite numerical values.
Exact/relative profiles refine guards without completing unsupported sites. -/
noncomputable section
namespace NumericalAdapters.FPBackend.Bindings
open FP.IEEE NumericalAdapters.Providers

def add (I : Interchange) [I.Valid] : Binary I.decode? where
  model := Add.model I.format
  guard := fun i => |Spec.add i| < I.format.overflowThreshold
  run := fun a => (Software.binary I .add .nearestEven a.1 a.2).value
  realizes := fun _ _ h g => Add.realizes I h.1 h.2 g

def sub (I : Interchange) [I.Valid] : Binary I.decode? where
  model := Sub.model I.format
  guard := fun i => |Spec.sub i| < I.format.overflowThreshold
  run := fun a => (Software.binary I .sub .nearestEven a.1 a.2).value
  realizes := fun _ _ h g => Sub.realizes I h.1 h.2 g

def mul (I : Interchange) [I.Valid] : Binary I.decode? where
  model := Mul.model I.format
  guard := fun i => |Spec.mul i| < I.format.overflowThreshold
  run := fun a => (Software.binary I .mul .nearestEven a.1 a.2).value
  realizes := fun _ _ h g => Mul.realizes I h.1 h.2 g

def div (I : Interchange) [I.Valid] : Binary I.decode? where
  model := Div.model I.format
  guard := fun i => i.2 ≠ 0 ∧ |Spec.div i| < I.format.overflowThreshold
  run := fun a => (Software.div I .nearestEven a.1 a.2).value
  realizes := fun _ _ h g => Div.realizes I h.1 h.2 g.1 g.2

def sqrt (I : Interchange) [I.Valid] : Unary I.decode? where
  model := Sqrt.model I.format
  guard := fun x => 0 ≤ x ∧ ¬ FP.IEEE.Spec.OverflowWithMode I.format .nearestEven (Real.sqrt x)
  run := fun a => (Software.sqrt I .nearestEven a).value
  realizes := fun _ _ h g => Sqrt.realizes I h g.1 g.2

def fma (I : Interchange) [I.Valid] : Ternary I.decode? where
  model := FMA.model I.format
  guard := fun i => |Spec.fma i| < I.format.overflowThreshold
  run := fun a => FMA.run I a.1 a.2.1 a.2.2
  realizes := fun _ _ h g => FMA.realizes I h.1 h.2.1 h.2.2 g

def relative {A S W : Type*} {rep : S → A → Prop} {decode : W → Option ℝ}
    (p : Binding rep decode) (F : Format) (exact : A → ℝ) : Binding rep decode :=
  p.restrict (fun x => p.guard x ∧ FP.Adapters.IEEECompletion.Strong F (exact x))
    (fun _ h => h.1)

def exact {A S W : Type*} {rep : S → A → Prop} {decode : W → Option ℝ}
    (p : Binding rep decode) (F : Format) (spec : A → ℝ) : Binding rep decode :=
  p.restrict (fun x => p.guard x ∧ F.Representable (spec x)) (fun _ h => h.1)

theorem mixed_law {A S W : Type*} {rep : S → A → Prop} {decode : W → Option ℝ}
    (p : Binding rep decode) (F : Format) (spec : A → ℝ)
    (hmodel : ∀ x, p.model x = F.roundFinite (spec x)) :
    Profiles.MixedProfile spec p.model p.guard (fun _ => F.unitRoundoff)
      (fun _ => F.minSubnormal/2) := by
  constructor
  intro x _
  rw [hmodel x]
  exact F.roundFinite_mixed_error _

theorem relative_law {A S W : Type*} {rep : S → A → Prop} {decode : W → Option ℝ}
    (p : Binding rep decode) (F : Format) (spec : A → ℝ)
    (hmodel : ∀ x, p.model x = F.roundFinite (spec x)) :
    Profiles.RelativeProfile spec (relative p F spec).model (relative p F spec).guard
      (fun _ => F.unitRoundoff) := by
  constructor
  intro x hg
  change Error.RelativeError F.unitRoundoff (spec x) (p.model x)
  rw [hmodel x]
  exact FP.Adapters.IEEECompletion.strong_relative F hg.2

theorem exact_law {A S W : Type*} {rep : S → A → Prop} {decode : W → Option ℝ}
    (p : Binding rep decode) (F : Format) (spec : A → ℝ)
    (hmodel : ∀ x, p.model x = F.roundFinite (spec x)) :
    Profiles.ExactProfile spec (exact p F spec).model (exact p F spec).guard := by
  constructor
  intro x hg
  change p.model x = spec x
  rw [hmodel x]
  exact F.roundFinite_exact hg.2

/-- Nearest-even conversion. The destination supplies both the range and error budget. -/
def convert (S D : Interchange) [S.Valid] [D.Valid] :
    Cast S.decode? D.decode? where
  model := D.format.roundFinite
  guard := fun x => |x| < D.format.overflowThreshold
  run := fun a => (Software.convert S D .nearestEven a).value
  realizes := by
    intro a x ha hu
    change S.decode? a = some x at ha
    rw [← Interchange.Datum.toRat?_decode] at ha
    obtain ⟨q,hq,hqx⟩ := Option.map_eq_some_iff.mp ha
    rw [Software.convert_finite S D .nearestEven a q hq,
      Software.roundWithMode_even_cast, hqx]
    simp only [Format.round?, if_pos hu]

theorem convert_mixed (S D : Interchange) [S.Valid] [D.Valid] :
    Profiles.MixedProfile id (convert S D).model (convert S D).guard
      (fun _ => D.format.unitRoundoff) (fun _ => D.format.minSubnormal / 2) :=
  mixed_law (convert S D) D.format id (fun _ => rfl)

theorem convert_relative (S D : Interchange) [S.Valid] [D.Valid] :
    Profiles.RelativeProfile id (relative (convert S D) D.format id).model
      (relative (convert S D) D.format id).guard (fun _ => D.format.unitRoundoff) :=
  relative_law (convert S D) D.format id (fun _ => rfl)

theorem convert_exact (S D : Interchange) [S.Valid] [D.Valid] :
    Profiles.ExactProfile id (exact (convert S D) D.format id).model
      (exact (convert S D) D.format id).guard :=
  exact_law (convert S D) D.format id (fun _ => rfl)

theorem add_mixed (I : Interchange) [I.Valid] :
    Profiles.MixedProfile Spec.add (add I).model (add I).guard (fun _ => I.format.unitRoundoff) (fun _ => I.format.minSubnormal/2) :=
  mixed_law (add I) I.format Spec.add (fun _ => rfl)

theorem add_relative (I : Interchange) [I.Valid] :
    Profiles.RelativeProfile Spec.add (relative (add I) I.format Spec.add).model (relative (add I) I.format Spec.add).guard (fun _ => I.format.unitRoundoff) :=
  relative_law (add I) I.format Spec.add (fun _ => rfl)

theorem add_exact (I : Interchange) [I.Valid] :
    Profiles.ExactProfile Spec.add (exact (add I) I.format Spec.add).model (exact (add I) I.format Spec.add).guard :=
  exact_law (add I) I.format Spec.add (fun _ => rfl)

theorem sub_mixed (I : Interchange) [I.Valid] :
    Profiles.MixedProfile Spec.sub (sub I).model (sub I).guard (fun _ => I.format.unitRoundoff) (fun _ => I.format.minSubnormal/2) :=
  mixed_law (sub I) I.format Spec.sub (fun _ => rfl)

theorem sub_relative (I : Interchange) [I.Valid] :
    Profiles.RelativeProfile Spec.sub (relative (sub I) I.format Spec.sub).model (relative (sub I) I.format Spec.sub).guard (fun _ => I.format.unitRoundoff) :=
  relative_law (sub I) I.format Spec.sub (fun _ => rfl)

theorem sub_exact (I : Interchange) [I.Valid] :
    Profiles.ExactProfile Spec.sub (exact (sub I) I.format Spec.sub).model (exact (sub I) I.format Spec.sub).guard :=
  exact_law (sub I) I.format Spec.sub (fun _ => rfl)

theorem mul_mixed (I : Interchange) [I.Valid] :
    Profiles.MixedProfile Spec.mul (mul I).model (mul I).guard (fun _ => I.format.unitRoundoff) (fun _ => I.format.minSubnormal/2) :=
  mixed_law (mul I) I.format Spec.mul (fun _ => rfl)

theorem mul_relative (I : Interchange) [I.Valid] :
    Profiles.RelativeProfile Spec.mul (relative (mul I) I.format Spec.mul).model (relative (mul I) I.format Spec.mul).guard (fun _ => I.format.unitRoundoff) :=
  relative_law (mul I) I.format Spec.mul (fun _ => rfl)

theorem mul_exact (I : Interchange) [I.Valid] :
    Profiles.ExactProfile Spec.mul (exact (mul I) I.format Spec.mul).model (exact (mul I) I.format Spec.mul).guard :=
  exact_law (mul I) I.format Spec.mul (fun _ => rfl)

theorem div_mixed (I : Interchange) [I.Valid] :
    Profiles.MixedProfile Spec.div (div I).model (div I).guard (fun _ => I.format.unitRoundoff) (fun _ => I.format.minSubnormal/2) :=
  mixed_law (div I) I.format Spec.div (fun _ => rfl)

theorem div_relative (I : Interchange) [I.Valid] :
    Profiles.RelativeProfile Spec.div (relative (div I) I.format Spec.div).model (relative (div I) I.format Spec.div).guard (fun _ => I.format.unitRoundoff) :=
  relative_law (div I) I.format Spec.div (fun _ => rfl)

theorem div_exact (I : Interchange) [I.Valid] :
    Profiles.ExactProfile Spec.div (exact (div I) I.format Spec.div).model (exact (div I) I.format Spec.div).guard :=
  exact_law (div I) I.format Spec.div (fun _ => rfl)

theorem sqrt_mixed (I : Interchange) [I.Valid] :
    Profiles.MixedProfile Spec.sqrt (sqrt I).model (sqrt I).guard (fun _ => I.format.unitRoundoff) (fun _ => I.format.minSubnormal/2) :=
  mixed_law (sqrt I) I.format Spec.sqrt (fun _ => rfl)

theorem sqrt_relative (I : Interchange) [I.Valid] :
    Profiles.RelativeProfile Spec.sqrt (relative (sqrt I) I.format Spec.sqrt).model (relative (sqrt I) I.format Spec.sqrt).guard (fun _ => I.format.unitRoundoff) :=
  relative_law (sqrt I) I.format Spec.sqrt (fun _ => rfl)

theorem sqrt_exact (I : Interchange) [I.Valid] :
    Profiles.ExactProfile Spec.sqrt (exact (sqrt I) I.format Spec.sqrt).model (exact (sqrt I) I.format Spec.sqrt).guard :=
  exact_law (sqrt I) I.format Spec.sqrt (fun _ => rfl)

theorem fma_mixed (I : Interchange) [I.Valid] :
    Profiles.MixedProfile Spec.fma (fma I).model (fma I).guard (fun _ => I.format.unitRoundoff) (fun _ => I.format.minSubnormal/2) :=
  mixed_law (fma I) I.format Spec.fma (fun _ => rfl)

theorem fma_relative (I : Interchange) [I.Valid] :
    Profiles.RelativeProfile Spec.fma (relative (fma I) I.format Spec.fma).model (relative (fma I) I.format Spec.fma).guard (fun _ => I.format.unitRoundoff) :=
  relative_law (fma I) I.format Spec.fma (fun _ => rfl)

theorem fma_exact (I : Interchange) [I.Valid] :
    Profiles.ExactProfile Spec.fma (exact (fma I) I.format Spec.fma).model (exact (fma I) I.format Spec.fma).guard :=
  exact_law (fma I) I.format Spec.fma (fun _ => rfl)

end NumericalAdapters.FPBackend.Bindings
