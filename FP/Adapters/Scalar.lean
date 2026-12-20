import NumericalAdapters.ScalarProfiles
import NumericalAdapters.Scalar
import FP.MixedError

/-! FP error profiles for the shared guarded scalar adapter contracts. -/
namespace FP.Adapters
open NumericalAdapters

abbrev RelativeContracts (model : ScalarModel) (guards : ScalarGuards) (uAdd uMul : ℝ) :=
  ErrorOn model guards (FP.RelativeError uAdd) (FP.RelativeError uMul)

abbrev MixedContracts (model : ScalarModel) (guards : ScalarGuards)
    (uAdd etaAdd uMul etaMul : ℝ) :=
  ErrorOn model guards (FP.MixedError uAdd etaAdd) (FP.MixedError uMul etaMul)

universe u
variable {α : Type u} {exec : ScalarExecution α} {model : ScalarModel}
  {guards : ScalarGuards} {uAdd etaAdd uMul etaMul : ℝ}

theorem RelativeContracts.mulAdd_witness
    (herr : RelativeContracts model guards uAdd uMul)
    (hreal : RealizesOn exec model guards)
    {a b c : α} {x y z : ℝ}
    (ha : exec.decode a = some x) (hb : exec.decode b = some y)
    (hc : exec.decode c = some z) (hm : guards.mul x y)
    (hs : guards.add (model.mul x y) z) :
    ∃ p r deltaMul deltaAdd : ℝ,
      exec.decode (exec.mul a b) = some p ∧
      exec.decode (exec.mulAdd a b c) = some r ∧
      |deltaMul| ≤ uMul ∧ p = (x * y) * (1 + deltaMul) ∧
      |deltaAdd| ≤ uAdd ∧ r = (p + z) * (1 + deltaAdd) := by
  obtain ⟨p, r, hp, hr, ⟨dm, hdm, hpm⟩, ⟨da, hda, hra⟩⟩ :=
    hreal.transfer_mulAdd herr ha hb hc hm hs
  exact ⟨p, r, dm, da, hp, hr, hdm, hpm, hda, hra⟩

theorem MixedContracts.mulAdd_decomposition
    (herr : MixedContracts model guards uAdd etaAdd uMul etaMul)
    (hreal : RealizesOn exec model guards)
    (huAdd : 0 ≤ uAdd) (hetaAdd : 0 ≤ etaAdd)
    (huMul : 0 ≤ uMul) (hetaMul : 0 ≤ etaMul)
    {a b c : α} {x y z : ℝ}
    (ha : exec.decode a = some x) (hb : exec.decode b = some y)
    (hc : exec.decode c = some z) (hm : guards.mul x y)
    (hs : guards.add (model.mul x y) z) :
    ∃ p r deltaMul rhoMul deltaAdd rhoAdd : ℝ,
      exec.decode (exec.mul a b) = some p ∧
      exec.decode (exec.mulAdd a b c) = some r ∧
      |deltaMul| ≤ uMul ∧ |rhoMul| ≤ etaMul ∧
      p = (x * y) * (1 + deltaMul) + rhoMul ∧
      |deltaAdd| ≤ uAdd ∧ |rhoAdd| ≤ etaAdd ∧
      r = (p + z) * (1 + deltaAdd) + rhoAdd := by
  obtain ⟨p, r, hp, hr, hpm, hra⟩ := hreal.transfer_mulAdd herr ha hb hc hm hs
  obtain ⟨dm, rm, hdm, hrm, hpm⟩ :=
    (FP.mixedError_decomposition huMul hetaMul).mp hpm
  obtain ⟨da, ra, hda, hra', hra⟩ :=
    (FP.mixedError_decomposition huAdd hetaAdd).mp hra
  exact ⟨p, r, dm, rm, da, ra, hp, hr, hdm, hrm, hpm, hda, hra', hra⟩

/-- Compose the two operation bounds, retaining both additive underflow budgets. -/
theorem MixedContracts.mulAdd_bound
    (herr : MixedContracts model guards uAdd etaAdd uMul etaMul)
    (hreal : RealizesOn exec model guards) (huAdd : 0 ≤ uAdd)
    {a b c : α} {x y z : ℝ}
    (ha : exec.decode a = some x) (hb : exec.decode b = some y)
    (hc : exec.decode c = some z) (hm : guards.mul x y)
    (hs : guards.add (model.mul x y) z) :
    ∃ r, exec.decode (exec.mulAdd a b c) = some r ∧
      |r - (x * y + z)| ≤ (1 + uAdd) * (uMul * |x * y| + etaMul) +
        uAdd * |x * y + z| + etaAdd :=
  NumericalAdapters.MixedContracts.mulAdd_bound herr hreal huAdd ha hb hc hm hs

end FP.Adapters
