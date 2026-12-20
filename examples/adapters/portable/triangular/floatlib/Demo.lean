import NumericalAdapters.ModeSelection
import TriangularDomain
import FloatLibFormatBounds
import FloatLibNumericalAdapter

noncomputable section
namespace PortableTriangularFloatLib
open NumericalAdapters PortableTriangular FloatLib.Floats.Formats.BinaryInterchange
open NumericalAdapters.FloatLibBackend

/-- Bind the four requested providers, retaining FloatLib's closed range cap. -/
def native (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (P : ℝ → Prop)
    (cover : ∀ z, P z → |z| ≤ Model.toReal (Model.posMaxFinite fmt)) :
    Native (Model fmt) (Model.roundAt fmt) P where
  exec := ⟨finiteDecode fmt,fun a b => (Bindings.add fmt hfmt).run (a,b),
    fun a b => (Bindings.mul fmt hfmt).run (a,b)⟩
  zero := Model.posZero fmt
  zero_rep := by simp [finiteDecode,Model.toReal_posZero fmt hfmt]
  sub := fun a b => (Bindings.sub fmt hfmt).run (a,b)
  div := fun a b => (Bindings.div fmt hfmt).run (a,b)
  realizes := ⟨fun a b x y ha hb hg => (Bindings.add fmt hfmt).realizes (a,b) (x,y)
      ⟨ha,hb⟩ ⟨(by intro h; cases h),cover _ hg⟩,
    fun a b x y ha hb hg => (Bindings.mul fmt hfmt).realizes (a,b) (x,y)
      ⟨ha,hb⟩ ⟨(by intro h; cases h),cover _ hg⟩⟩
  sub_realizes := fun a b x y ha hb hg => (Bindings.sub fmt hfmt).realizes (a,b) (x,y)
    ⟨ha,hb⟩ ⟨(by intro h; cases h),cover _ hg⟩
  div_realizes := fun a b x y ha hb hn hg => (Bindings.div fmt hfmt).realizes (a,b) (x,y)
    ⟨ha,hb⟩ ⟨fun _ => hn,cover _ hg⟩

theorem box_cover (fmt : FloatFormat) (hmax : 8 ≤ Model.toReal (Model.posMaxFinite fmt)) :
    ∀ z, PortableTriangular.Domain.Box z → |z| ≤ Model.toReal (Model.posMaxFinite fmt) :=
  fun _ hz => hz.trans hmax

theorem rounding (fmt : FloatFormat) (bounds : FloatLibFormatBounds.Bounds fmt) :
    PortableTriangular.Domain.Rounding (Model.roundAt fmt) (Model.unitRoundoffAt fmt) (Model.underflowErrorAt fmt) :=
  ⟨Model.roundAt_zero fmt,unit_nonneg fmt,underflow_nonneg fmt,bounds.unit,bounds.floor,
    fun _ _ => round_mixed fmt _⟩

def run (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (a : Fin 2 → Fin 2 → Model fmt) (rhs : Fin 2 → Model fmt) : Fin 2 → Model fmt :=
  solve (Model.posZero fmt)
    (fun a b => (Bindings.add fmt hfmt).run (a,b)) (fun a b => (Bindings.mul fmt hfmt).run (a,b))
    (fun a b => (Bindings.sub fmt hfmt).run (a,b)) (fun a b => (Bindings.div fmt hfmt).run (a,b)) a rhs

theorem mixed (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (bounds : FloatLibFormatBounds.Bounds fmt)
    {a : Fin 2 → Fin 2 → Model fmt} {rhs : Fin 2 → Model fmt}
    {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (ha : MatrixRep (finiteDecode fmt) a A) (hb : FunctionRep (finiteDecode fmt) rhs b)
    (domain : PortableTriangular.Domain.Inputs A b) :
    ∃ x : Fin 2 → ℝ, FunctionRep (finiteDecode fmt) (run fmt hfmt a rhs) x ∧
      BackwardError (Error.gamma (Model.unitRoundoffAt fmt) 6)
        (fun i => rowFloor (Model.unitRoundoffAt fmt) (Model.underflowErrorAt fmt) 2 (A i i)) A b x := by
  let r := rounding fmt bounds
  exact native_mixed_backward
    (native fmt hfmt PortableTriangular.Domain.Box (box_cover fmt (by linarith [bounds.maximum])))
    r.u_nonneg r.eta_nonneg r.law a rhs A b ha hb (PortableTriangular.Domain.input_upper domain)
    (PortableTriangular.Domain.mixed_guards r domain) (PortableTriangular.Domain.gamma_size r)

theorem relative (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (bounds : FloatLibFormatBounds.Bounds fmt)
    (hmin : Model.minNormalAt fmt ≤ 1/256)
    {a : Fin 2 → Fin 2 → Model fmt} {rhs : Fin 2 → Model fmt}
    {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (ha : MatrixRep (finiteDecode fmt) a A) (hb : FunctionRep (finiteDecode fmt) rhs b)
    (domain : PortableTriangular.Domain.Inputs A b)
    (sep : A 0 1 = 0 ∨ A 0 1 ≤ -(1/16 : ℝ)) :
    ∃ x : Fin 2 → ℝ, FunctionRep (finiteDecode fmt) (run fmt hfmt a rhs) x ∧
      BackwardError (Error.gamma (Model.unitRoundoffAt fmt) 6) (fun _ => 0) A b x := by
  let r := rounding fmt bounds
  have cover : ∀ z, PortableTriangular.Domain.Strong z → |z| ≤ Model.toReal (Model.posMaxFinite fmt) :=
    fun z hz => box_cover fmt (by linarith [bounds.maximum]) z hz.1
  have rel : ∀ z, PortableTriangular.Domain.Strong z →
      Error.RelativeError (Model.unitRoundoffAt fmt) z (Model.roundAt fmt z) := by
    intro z hz
    apply round_relative fmt z
    exact hz.2.elim Or.inl (fun hm => Or.inr (hmin.trans hm))
  exact native_relative_backward (native fmt hfmt PortableTriangular.Domain.Strong cover) r.u_nonneg rel
    a rhs A b ha hb (PortableTriangular.Domain.input_upper domain)
    (PortableTriangular.Domain.relative_guards r domain sep) (PortableTriangular.Domain.gamma_size r)

theorem minimum32 : Model.minNormalAt FloatFormat.binary32 ≤ (1/256 : ℝ) := by
  change (2 : ℝ)^FloatFormat.binary32.minNormalExponent ≤ 1/256
  calc
    _ ≤ (2 : ℝ)^(-8 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by decide)
    _ = _ := by norm_num

theorem minimum64 : Model.minNormalAt FloatFormat.binary64 ≤ (1/256 : ℝ) := by
  change (2 : ℝ)^FloatFormat.binary64.minNormalExponent ≤ 1/256
  calc
    _ ≤ (2 : ℝ)^(-8 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by decide)
    _ = _ := by norm_num

abbrev mixed32 := @mixed FloatFormat.binary32 FloatFormat.isIEEE_binary32 FloatLibFormatBounds.bounds32
abbrev mixed64 := @mixed FloatFormat.binary64 FloatFormat.isIEEE_binary64 FloatLibFormatBounds.bounds64
abbrev relative32 := @relative FloatFormat.binary32 FloatFormat.isIEEE_binary32 FloatLibFormatBounds.bounds32 minimum32
abbrev relative64 := @relative FloatFormat.binary64 FloatFormat.isIEEE_binary64 FloatLibFormatBounds.bounds64 minimum64

end PortableTriangularFloatLib

/-- info: 'PortableTriangularFloatLib.mixed32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangularFloatLib.mixed32

/-- info: 'PortableTriangularFloatLib.mixed64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangularFloatLib.mixed64

/-- info: 'PortableTriangularFloatLib.relative32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangularFloatLib.relative32

/-- info: 'PortableTriangularFloatLib.relative64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangularFloatLib.relative64

namespace PortableTriangularFloatLib
open NumericalAdapters FloatLib.Floats.Formats.BinaryInterchange
open NumericalAdapters.FloatLibBackend

/-- Only the verified nearest-even finite binding is supplied here. -/
noncomputable def addition (fmt : FloatFormat) (h : fmt.isIEEE = true) :
    ModeProvider (fun _ => Providers.Binary (finiteDecode fmt)) :=
  ⟨fun m => m = .nearestEven, fun _ => inferInstance, fun _ _ => Bindings.add fmt h⟩

theorem supported (fmt : FloatFormat) (h : fmt.isIEEE = true) :
    (addition fmt h).lookup .nearestEven = some (Bindings.add fmt h) :=
  (addition fmt h).lookup_supported _ rfl

theorem unavailable (fmt : FloatFormat) (h : fmt.isIEEE = true) (m : Mode)
    (hm : m ≠ .nearestEven) : (addition fmt h).lookup m = none :=
  ((addition fmt h).lookup_none _).mpr hm

end PortableTriangularFloatLib

/-- info: 'PortableTriangularFloatLib.supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangularFloatLib.supported

/-- info: 'PortableTriangularFloatLib.unavailable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangularFloatLib.unavailable
