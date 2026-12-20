import FloatLibNumericalAdapter.Scalar

/-! Native nearest-even operation refinements and profiles for FloatLib. -/
noncomputable section
namespace NumericalAdapters.FloatLibBackend
open FloatLib.Floats.Formats.BinaryInterchange Profiles

inductive BinaryOp where
  | add | sub | mul | div
  deriving DecidableEq

def BinaryOp.exact : BinaryOp → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

def execute {fmt : FloatFormat} : BinaryOp → Model fmt → Model fmt → Model fmt
  | .add => Model.add
  | .sub => Model.sub
  | .mul => Model.mul
  | .div => Model.div

def Site (fmt : FloatFormat) (op : BinaryOp) (x y : ℝ) : Prop :=
  (op = .div → y ≠ 0) ∧ |BinaryOp.exact op x y| ≤ Model.toReal (Model.posMaxFinite fmt)

theorem binary_realizes (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (op : BinaryOp)
    {a b : Model fmt} {x y : ℝ}
    (ha : finiteDecode fmt a = some x) (hb : finiteDecode fmt b = some y)
    (hg : Site fmt op x y) :
    finiteDecode fmt (execute op a b) = some (Model.roundAt fmt (BinaryOp.exact op x y)) := by
  obtain ⟨hfa,hax⟩ := finiteDecode_some ha
  obtain ⟨hfb,hby⟩ := finiteDecode_some hb
  cases op with
  | add =>
      have hf := Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite a b hfmt hfa hfb
        (by simpa only [hax,hby,BinaryOp.exact] using hg.2)
      have hv := Model.toReal_add_eq_roundAt a b hfmt hfa hfb hf
      simp only [execute,finiteDecode,hf,ite_true,hv,hax,hby,BinaryOp.exact]
  | sub =>
      have hf := Model.isFinite_sub_of_abs_toReal_sub_le_posMaxFinite a b hfmt hfa hfb
        (by simpa only [hax,hby,BinaryOp.exact] using hg.2)
      have hv := Model.toReal_sub_eq_roundAt a b hfmt hfa hfb hf
      simp only [execute,finiteDecode,hf,ite_true,hv,hax,hby,BinaryOp.exact]
  | mul =>
      have hf := Model.isFinite_mul_of_abs_mul_le_posMaxFinite a b hfmt hfa hfb
        (by simpa only [hax,hby,BinaryOp.exact,← abs_mul] using hg.2)
      have hv := Model.toReal_mul_eq_roundAt a b hfmt hfa hfb hf
      simp only [execute,finiteDecode,hf,ite_true,hv,hax,hby,BinaryOp.exact]
  | div =>
      have hz : Model.isZero b = false := Bool.eq_false_iff.mpr (by
        intro h
        exact hg.1 rfl (hby.symm.trans (Model.toReal_eq_zero_of_isZero b h)))
      have hf := Model.isFinite_div_of_abs_div_le_posMaxFinite a b hfmt hfa hfb hz
        (by simpa only [hax,hby,BinaryOp.exact] using hg.2)
      have hv := Model.toReal_div_eq_roundAt a b hfmt hfa hfb hz hf
      simp only [execute,finiteDecode,hf,ite_true,hv,hax,hby,BinaryOp.exact]


theorem sqrt_realizes (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    {a : Model fmt} {x : ℝ} (ha : finiteDecode fmt a = some x) (hx : 0 ≤ x) :
    finiteDecode fmt (Model.sqrt a) = some (Model.roundAt fmt (Real.sqrt x)) := by
  obtain ⟨hfa,hax⟩ := finiteDecode_some ha
  have hd := Model.isZero_or_signBit_eq_false_of_toReal_nonneg a hfa (by simpa only [hax] using hx)
  have hf := Model.isFinite_sqrt_of_isFinite a hfmt hfa hd
  have hv := Model.toReal_sqrt_eq_roundAt a hfmt hfa hd
  simp only [finiteDecode,hf,ite_true,hv,hax]


def fmaRun {fmt : FloatFormat} (a b c : Model fmt) : Model fmt :=
  Model.fmaWithRounding .nearestEven a b c

theorem fma_realizes (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    {a b c : Model fmt} {x y z : ℝ}
    (ha : finiteDecode fmt a = some x) (hb : finiteDecode fmt b = some y)
    (hc : finiteDecode fmt c = some z)
    (hu : |x*y+z| ≤ Model.toReal (Model.posMaxFinite fmt)) :
    finiteDecode fmt (fmaRun a b c) = some (Model.roundAt fmt (x*y+z)) := by
  obtain ⟨hfa,hax⟩ := finiteDecode_some ha
  obtain ⟨hfb,hby⟩ := finiteDecode_some hb
  obtain ⟨hfc,hcz⟩ := finiteDecode_some hc
  have hf := Model.isFinite_fma_of_abs_toReal_fma_le_posMaxFinite a b c hfmt hfa hfb hfc
    (by simpa only [hax,hby,hcz] using hu)
  have hv := Model.toReal_fma_eq_roundAt a b c hfmt hfa hfb hfc hf
  simp only [fmaRun,Model.fmaWithRounding,finiteDecode,hf,ite_true,hv,hax,hby,hcz]

end NumericalAdapters.FloatLibBackend
