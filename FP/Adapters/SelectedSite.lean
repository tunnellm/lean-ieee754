import FP.Adapters.RichIEEE
import FP.Adapters.ModeProfile
import NumericalAdapters.RichProviders

/-! A selected site packages one total software execution, its result
specification, and the proof connecting its finite projection to one
rounding of the mathematical operation. -/
noncomputable section
namespace FP.Adapters.Selected
open FP.IEEE NumericalAdapters ModeProfile

structure Site (I : Interchange) (m : Mode) {S A : Type*} (rep : S → A → Prop)
    (exactValue : A → ℝ) (domain : A → Prop) (spec : S → Result I.Word → Prop) where
  run : S → Result I.Word
  correct : ∀ s, spec s (run s)
  finite : ∀ s x, rep s x → domain x → InRange I.format m (exactValue x) →
    I.decode? (run s).value = some (round I.format m (exactValue x))

namespace Site
variable {I : Interchange} [I.Valid] {m : Mode} {S A : Type*} {rep : S → A → Prop}
    {v : A → ℝ} {domain : A → Prop} {spec : S → Result I.Word → Prop}
    (p : Site I m rep v domain spec)

def rich : Providers.RichBinding rep I.decode? (BitVec (I.format.fractionBits - 1)) where
  operation := RichIEEE.operation I p.run
  model x := round I.format m (v x)
  guard x := domain x ∧ InRange I.format m (v x)
  realizes s x hr hg := (RichIEEE.operation_finite I p.run s).trans (p.finite s x hr hg.1 hg.2)

theorem total (s : S) : ∃ flags, (p.rich.apply s).flags.map EventLog.restore = some flags ∧
    spec s ⟨(p.rich.apply s).word, flags⟩ :=
  ⟨_, RichIEEE.operation_restore I p.run s, p.correct s⟩

variable {s : S} {x : A}

theorem mixed (hr : rep s x) (hg : p.rich.guard x) :
    ∃ y, (p.rich.apply s).finiteOnly = some y ∧
      Error.MixedError (u I.format m) (eta I.format m) (v x) y :=
  ⟨_, p.rich.realizes s x hr hg, ModeProfile.mixed _ _ _⟩

theorem relative (hr : rep s x) (hg : p.rich.guard x) (hn : Strong I.format (v x)) :
    ∃ y, (p.rich.apply s).finiteOnly = some y ∧ Error.RelativeError (u I.format m) (v x) y :=
  ⟨_, p.rich.realizes s x hr hg, ModeProfile.relative _ _ hn⟩

theorem exact_value (hr : rep s x) (hg : p.rich.guard x) (he : I.format.Representable (v x)) :
    (p.rich.apply s).finiteOnly = some (v x) :=
  (p.rich.realizes s x hr hg).trans (congrArg some (exact_round _ _ he))

end Site
end FP.Adapters.Selected
