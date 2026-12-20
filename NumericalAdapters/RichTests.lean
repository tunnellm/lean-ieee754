import NumericalAdapters.Rich

namespace NumericalAdapters.RichTests

private abbrev W := Observation Nat
private abbrev Op := RichOp W W Nat Observation.toReal?
private def reader : Observation.Reader W Nat Observation.toReal? := ⟨id, fun _ => rfl⟩
private def keep : Op := ⟨fun w => (w, none), reader⟩
private def signSensitive : Op :=
  ⟨fun w => (match w with
    | .zero s => .infinity s
    | _ => w, some FlagSet.clear), reader⟩

example (s : Bool) : keep.finiteOnly (.zero s) = some 0 := rfl
example (s : Bool) : keep.finiteOnly (.infinity s) = none := rfl
example (s k : Bool) (p : Nat) : keep.finiteOnly (.nan s k p) = none := rfl
example (s : Bool) : ((keep.thenOp signSensitive).apply (.zero s)).observed =
    .infinity s := rfl
example (s : Bool) : (signSensitive.resume
    ((keep.apply (.zero s)).mapPayload (fun _ => ()))).word = .infinity s := rfl
example (w : W) : ((keep.thenOp signSensitive).apply w).flags = none := rfl

private def saturate (maximum : ℝ) : Op :=
  ⟨fun _ => (.normal maximum, some (FlagSet.single .overflow)), reader⟩

example (w : W) (maximum : ℝ) :
    (saturate maximum).finiteOnly w = some maximum ∧
    ((saturate maximum).apply w).flags.map (· .overflow) = some true := ⟨rfl, rfl⟩

end NumericalAdapters.RichTests

/-- info: 'NumericalAdapters.Outcome.map_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Outcome.map_finite

/-- info: 'NumericalAdapters.RichOp.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.RichOp.projection

/-- info: 'NumericalAdapters.RichOp.then_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.RichOp.then_apply

/-- info: 'NumericalAdapters.RichOp.then_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.RichOp.then_finite

/-- info: 'NumericalAdapters.RichOp.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.RichOp.realizes

/-- info: 'NumericalAdapters.Logged.observe_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Logged.observe_finite
