import FP.Adapters.SelectedSum
import NumericalAdapters.MixedSum

/-! Widen before each addition, then convert the computed accumulator.
Modes are independent, including the destination mode at narrowing. -/
noncomputable section
namespace FP.Adapters.Selected.Mixed
open FP.IEEE NumericalAdapters ModeProfile

inductive Stage where
  | input | accumulate | output
  deriving DecidableEq

variable (mi ma mo : Mode)

/-- The widening is an actual conversion with a proved zero error budget. -/
def input : Providers.Cast fp32.decode? fp64.decode? where
  model := id
  guard _ := True
  run w := ((convert fp32 fp64 mi).run w).value
  realizes _ _ h _ := ((convert fp32 fp64 mi).rich.projection _).symm.trans (widen mi h).1

abbrev plus64 := (add fp64 ma).rich.finiteOnly
abbrev output := (convert fp64 fp32 mo).rich.finiteOnly

def step (s : fp64.Word) (a : fp32.Word) : Logged Stage fp64.Word :=
  Logged.bind (EventLog.record .input ((convert fp32 fp64 mi).run a)) fun b =>
    EventLog.record .accumulate ((add fp64 ma).run (s,b))

def log (xs : List fp32.Word) : Logged Stage fp32.Word :=
  Logged.bind (Logged.fold (step mi ma) (Logged.pure (positiveZero fp64)) xs) fun y =>
    EventLog.record .output ((convert fp64 fp32 mo).run y)

def result (xs : List fp32.Word) :=
  Logged.observe (log mi ma mo xs) (RichIEEE.reader fp32)

theorem flags (xs : List fp32.Word) (f : Signal) :
    (result mi ma mo xs).flags.map (· f) = some true ↔
      ∃ e ∈ (log mi ma mo xs).sites, e.raised f = true := by
  change some (Logged.finish FlagSet.clear _ f) = some true ↔ _
  simp [Logged.finish_iff, FlagSet.clear]

theorem raw (xs : List fp32.Word) :
    (result mi ma mo xs).word =
      (output mo).run (MixedSum.accumulate (input mi) (plus64 ma) (positiveZero fp64) xs) := by
  change (output mo).run
    (Logged.fold (step mi ma) (Logged.pure (positiveZero fp64)) xs).value = _
  rw [Logged.fold_value]
  rfl

theorem bound {xs : List fp32.Word} {ys : List ℝ} (hx : ListRep fp32.decode? xs ys)
    (hg : FoldGuards (MixedSum.step (input mi) (plus64 ma))
      (MixedSum.site (input mi) (plus64 ma)) 0 ys)
    (go : (output mo).guard (ys.foldl (MixedSum.step (input mi) (plus64 ma)) 0)) :
    ∃ z, (result mi ma mo xs).finiteOnly = some z ∧
      Error.MixedError (u binary32 mo)
        ((1 + u binary32 mo) * MixedSum.budget 0 0 (u binary64 ma) (eta binary64 ma) 0 0 ys +
          eta binary32 mo) ys.sum z := by
  have hp : (result mi ma mo xs).finiteOnly = fp32.decode? (result mi ma mo xs).word :=
    Logged.observe_finite _ _ _
  rw [hp, raw]
  exact MixedSum.mixed (input mi) (plus64 ma) (output mo)
    ⟨fun x _ => by simp [input, Error.MixedError]⟩
    ⟨fun i _ => ModeProfile.mixed binary64 ma (i.1 + i.2)⟩
    (u_pos binary64 ma).le (u_pos binary32 mo).le
    ⟨fun x _ => ModeProfile.mixed binary32 mo x⟩ (decode_zero fp64) hx hg go

end FP.Adapters.Selected.Mixed
