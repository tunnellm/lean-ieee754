import FP.Adapters.IEEECompletion
import NumericalAdapters.Nearest

/-! Concrete nearest-even suppliers. The decoder's complete finite value set
includes signed zeros and subnormals; overflow is excluded by an explicit guard. -/
noncomputable section
namespace FP.Adapters.IEEENearest
open FP.IEEE NumericalAdapters

theorem represents (I : Interchange) [I.Valid] (x : ℝ) :
    NumericalAdapters.Representable I.decode? x ↔ I.format.Representable x := by
  constructor
  · rintro ⟨a,ha⟩
    change I.decode? a = some x at ha
    unfold Interchange.decode? at ha
    split_ifs at ha with hf
    · have hx := Option.some.inj ha
      exact hx ▸ I.value_representable a hf
  · rintro ⟨m,e,hl,hu,hm,hx⟩
    let q : ℚ := (m:ℚ)*(2:ℚ)^e
    have hq : (q:ℝ) = x := by
      dsimp [q]
      push_cast
      exact hx.symm
    have hr : I.format.Representable (q:ℝ) := by
      rw [hq]
      exact ⟨m,e,hl,hu,hm,hx⟩
    exact ⟨(Software.roundWithMode I .nearestEven q false).value,
      by simpa only [hq] using (Software.roundWithMode_exact I .nearestEven q false hr).1⟩

theorem rounded_nearest (I : Interchange) [I.Valid] (x : ℝ)
    (hx : |x| < I.format.overflowThreshold) :
    Nearest (NumericalAdapters.Representable I.decode?) x (I.format.roundFinite x) := by
  refine ⟨(represents I _).mpr (I.format.roundFinite_representable hx), ?_⟩
  intro z hz
  simpa only [abs_sub_comm] using
    I.format.roundFinite_nearest x z ((represents I z).mp hz)

theorem run_nearest (I : Interchange) [I.Valid] (q : ℚ) (sign : Bool)
    (hq : |(q:ℝ)| < I.format.overflowThreshold) :
    ∃ value, I.decode? (Software.roundWithMode I .nearestEven q sign).value = some value ∧
      Nearest (NumericalAdapters.Representable I.decode?) (q:ℝ) value := by
  refine ⟨I.format.roundFinite (q:ℝ), ?_, rounded_nearest I _ hq⟩
  rw [Software.roundWithMode_even_cast,Format.round?,if_pos hq]

theorem adapter (I : Interchange) [I.Valid] (sign : Bool) :
    FiniteNearestAdapter I.decode? (fun q:ℚ => (q:ℝ))
      (fun q => (Software.roundWithMode I .nearestEven q sign).value)
      I.format.Representable (fun q => |(q:ℝ)| < I.format.overflowThreshold) where
  represents := represents I
  nearest := fun q hq => run_nearest I q sign hq

theorem any_choice_off_ties (I : Interchange) [I.Valid] (q : ℚ) (sign : Bool)
    (hq : |(q:ℝ)| < I.format.overflowThreshold) (select : ℝ → ℝ)
    (hs : Nearest I.format.Representable (q:ℝ) (select (q:ℝ)))
    (ht : NoNearestTie I.format.Representable (q:ℝ)) :
    I.decode? (Software.roundWithMode I .nearestEven q sign).value = some (select (q:ℝ)) :=
  (adapter I sign).selected_off_ties select hq hs ht

theorem exact_all_modes (I : Interchange) [I.Valid] (mode : RoundingMode)
    (q : ℚ) (sign : Bool) (hq : NumericalAdapters.Representable I.decode? (q:ℝ)) :
    I.decode? (Software.roundWithMode I mode q sign).value = some (q:ℝ) :=
  (Software.roundWithMode_exact I mode q sign ((represents I _).mp hq)).1

end FP.Adapters.IEEENearest
