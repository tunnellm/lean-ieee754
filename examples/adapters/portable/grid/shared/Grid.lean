import NumericalAdapters.Providers
import NumericalAdapters.RangeBase

/-! An independent backend on rational inputs. Stored routines use exact
rationals and floor once per call. The real-valued model is proof-only. -/
namespace Grid
open NumericalAdapters Providers Profiles FP.Range

def fused (i : ℚ × ℚ × ℚ) : ℚ := (⌊i.1 * i.2.1 + i.2.2⌋ : ℤ)
def scale (r : ℚ) : ℤ := ⌊(1 / 2 : ℚ) * r + 1 / 4⌋

-- Rounding the product first would give zero.
example : fused (1 / 2, 3 / 2, 1 / 2) = 1 := by decide +kernel
example : scale (fused (1 / 2, 3 / 2, 1 / 2)) = 0 := by decide +kernel

noncomputable section
def decode (x : ℚ) : Option ℝ := some x
def readInt (x : ℤ) : Option ℝ := some x

def params : Params := ⟨0, 1, 64⟩

private theorem floor_cast (r : ℚ) : (⌊(r : ℝ)⌋ : ℤ) = ⌊r⌋ :=
  Rat.floor_cast r

def step : Ternary decode where
  run := fused
  guard i := |Spec.fma i| < (params.threshold : ℝ)
  model i := ⌊Spec.fma i⌋
  realizes := by
    rintro ⟨s, x, c⟩ ⟨a, b, d⟩ h _
    simp only [TripleRep, PairRep, ScalarRep, decode, Option.some.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp only [decode, fused, Rat.cast_intCast, Spec.fma, Option.some.injEq]
    rw [← Rat.cast_mul, ← Rat.cast_add, floor_cast]

def output : Binding (ScalarRep decode) readInt where
  run := scale
  guard r := |r| ≤ 64
  model r := ⌊(1 / 2 : ℝ) * r + 1 / 4⌋
  realizes := by
    intro s x h _
    simp only [ScalarRep, decode, Option.some.injEq] at h
    subst x
    have he : (1 / 2 : ℝ) * (s : ℝ) + 1 / 4 = (((1 / 2 : ℚ) * s + 1 / 4 : ℚ) : ℝ) := by
      push_cast
      rfl
    simp only [readInt, scale, he, floor_cast]

private theorem floor_error (x : ℝ) : Error.MixedError 0 1 x ⌊x⌋ := by
  rw [Error.MixedError, zero_mul, zero_add, abs_le]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

theorem fused_law : MixedProfile Spec.fma step.model step.guard
    (fun _ => (params.u : ℝ)) (fun _ => (params.ε : ℝ)) := by
  constructor
  intro i _
  simpa only [step, params, Rat.cast_zero, Rat.cast_one] using floor_error (Spec.fma i)

theorem scale_law : MixedProfile (fun y => (1 / 2 : ℝ) * y + 1 / 4)
    output.model output.guard (fun _ => 0) (fun _ => 1) :=
  ⟨fun _ _ => floor_error _⟩

end
end Grid

/-- info: 'Grid.fused_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Grid.fused_law

/-- info: 'Grid.scale_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Grid.scale_law
