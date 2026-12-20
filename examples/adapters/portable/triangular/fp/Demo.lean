import SelectedSolve
import TriangularDomain
import FPFormatBounds
import FPAdapter

noncomputable section
namespace PortableTriangularFP
open NumericalAdapters PortableTriangular FP.IEEE

/-- The algorithm requests add/mul/sub/div only, each supplied independently. -/
def native (I : Interchange) [I.Valid] (P : ℝ → Prop)
    (cover : ∀ z, P z → |z| < I.format.overflowThreshold) :
    Native I.Word I.format.roundFinite P where
  exec := ⟨I.decode?,fun a b => (FPBackend.Bindings.add I).run (a,b),fun a b => (FPBackend.Bindings.mul I).run (a,b)⟩
  zero := (Interchange.Datum.zero false).encode
  zero_rep := by
    have hz := Interchange.Datum.toRat?_decode I (Interchange.Datum.zero false).encode
    simpa using hz.symm
  sub := fun a b => (FPBackend.Bindings.sub I).run (a,b)
  div := fun a b => (FPBackend.Bindings.div I).run (a,b)
  realizes := ⟨fun a b x y ha hb hg => (FPBackend.Bindings.add I).realizes (a,b) (x,y) ⟨ha,hb⟩ (cover _ hg),
    fun a b x y ha hb hg => (FPBackend.Bindings.mul I).realizes (a,b) (x,y) ⟨ha,hb⟩ (cover _ hg)⟩
  sub_realizes := fun a b x y ha hb hg => (FPBackend.Bindings.sub I).realizes (a,b) (x,y) ⟨ha,hb⟩ (cover _ hg)
  div_realizes := fun a b x y ha hb hn hg => (FPBackend.Bindings.div I).realizes (a,b) (x,y) ⟨ha,hb⟩ ⟨hn,cover _ hg⟩

theorem box_cover (I : Interchange) (hmax : 8 < I.format.overflowThreshold) :
    ∀ z, PortableTriangular.Domain.Box z → |z| < I.format.overflowThreshold := fun _ hz => lt_of_le_of_lt hz hmax

theorem rounding (I : Interchange) [I.Valid] (bounds : FPFormatBounds.Bounds I.format) :
    PortableTriangular.Domain.Rounding I.format.roundFinite I.format.unitRoundoff (I.format.minSubnormal/2) :=
  ⟨I.format.roundFinite_zero,I.format.unitRoundoff_pos.le,
    by unfold Format.minSubnormal; positivity,bounds.unit,bounds.floor,
    fun _ _ => I.format.roundFinite_mixed_error _⟩

def run (I : Interchange) [I.Valid] (a : Fin 2 → Fin 2 → I.Word) (rhs : Fin 2 → I.Word) : Fin 2 → I.Word :=
  solve (Interchange.Datum.zero false).encode
    (fun a b => (FPBackend.Bindings.add I).run (a,b)) (fun a b => (FPBackend.Bindings.mul I).run (a,b))
    (fun a b => (FPBackend.Bindings.sub I).run (a,b)) (fun a b => (FPBackend.Bindings.div I).run (a,b)) a rhs

theorem mixed (I : Interchange) [I.Valid] (bounds : FPFormatBounds.Bounds I.format)
    {a : Fin 2 → Fin 2 → I.Word} {rhs : Fin 2 → I.Word}
    {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (ha : MatrixRep I.decode? a A) (hb : FunctionRep I.decode? rhs b) (domain : PortableTriangular.Domain.Inputs A b) :
    ∃ x : Fin 2 → ℝ, FunctionRep I.decode? (run I a rhs) x ∧
      BackwardError (Error.gamma I.format.unitRoundoff 6)
        (fun i => rowFloor I.format.unitRoundoff (I.format.minSubnormal/2) 2 (A i i)) A b x := by
  let r := rounding I bounds
  exact native_mixed_backward
    (native I PortableTriangular.Domain.Box (box_cover I (by linarith [bounds.maximum])))
    r.u_nonneg r.eta_nonneg r.law a rhs A b ha hb (PortableTriangular.Domain.input_upper domain)
    (PortableTriangular.Domain.mixed_guards r domain) (PortableTriangular.Domain.gamma_size r)

theorem relative (I : Interchange) [I.Valid] (bounds : FPFormatBounds.Bounds I.format)
    (hmin : I.format.minNormal ≤ 1/256)
    {a : Fin 2 → Fin 2 → I.Word} {rhs : Fin 2 → I.Word}
    {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (ha : MatrixRep I.decode? a A) (hb : FunctionRep I.decode? rhs b) (domain : PortableTriangular.Domain.Inputs A b)
    (sep : A 0 1 = 0 ∨ A 0 1 ≤ -(1/16 : ℝ)) :
    ∃ x : Fin 2 → ℝ, FunctionRep I.decode? (run I a rhs) x ∧
      BackwardError (Error.gamma I.format.unitRoundoff 6) (fun _ => 0) A b x := by
  let r := rounding I bounds
  have cover : ∀ z, PortableTriangular.Domain.Strong z → |z| < I.format.overflowThreshold :=
    fun z hz => box_cover I (by linarith [bounds.maximum]) z hz.1
  have rel : ∀ z, PortableTriangular.Domain.Strong z → Error.RelativeError I.format.unitRoundoff z (I.format.roundFinite z) := by
    intro z hz
    apply I.format.roundFinite_relativeError
    rcases hz.2 with hz0 | hzmin
    · exact Or.inl hz0
    · exact Or.inr ⟨hmin.trans hzmin,cover z hz⟩
  exact native_relative_backward (native I PortableTriangular.Domain.Strong cover) r.u_nonneg rel
    a rhs A b ha hb (PortableTriangular.Domain.input_upper domain) (PortableTriangular.Domain.relative_guards r domain sep) (PortableTriangular.Domain.gamma_size r)

theorem minimum32 : FP.IEEE.binary32.minNormal ≤ (1/256 : ℝ) := by
  calc
    _ ≤ (2 : ℝ)^(-8 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num [FP.IEEE.binary32])
    _ = _ := by norm_num

theorem minimum64 : FP.IEEE.binary64.minNormal ≤ (1/256 : ℝ) := by
  calc
    _ ≤ (2 : ℝ)^(-8 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num [FP.IEEE.binary64])
    _ = _ := by norm_num

abbrev mixed32 := @mixed FPBackend.binary32 _ FPFormatBounds.bounds32
abbrev mixed64 := @mixed FPBackend.binary64 _ FPFormatBounds.bounds64
abbrev relative32 := @relative FPBackend.binary32 _ FPFormatBounds.bounds32 minimum32
abbrev relative64 := @relative FPBackend.binary64 _ FPFormatBounds.bounds64 minimum64

end PortableTriangularFP

/-- info: 'PortableTriangularFP.mixed32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangularFP.mixed32

/-- info: 'PortableTriangularFP.mixed64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangularFP.mixed64

/-- info: 'PortableTriangularFP.relative32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangularFP.relative32

/-- info: 'PortableTriangularFP.relative64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangularFP.relative64
