import NumericalAdapters.Enclosure

namespace NumericalAdapters.Enclosure.Tests
open FP.Range

private def grid : Supplier :=
  ⟨fun x => some ⌊x⌋,fun x => some ⌈x⌉,
    fun x _ h => (Option.some.inj h) ▸ Int.floor_le x,
    fun x _ h => (Option.some.inj h) ▸ Int.le_ceil x⟩

private def missing : Supplier :=
  ⟨fun _ => none, fun _ => none, by simp, by simp⟩

example : expression grid ⟨-2,1⟩ ⟨-3,4⟩ ⟨1,2⟩ ⟨-2,-1⟩ = some ⟨-8,7⟩ := by decide +kernel
example : (div grid ⟨1,1⟩ ⟨-1,1⟩).isSome = false := by decide +kernel
example : (mul missing ⟨1,2⟩ ⟨-1,3⟩).isSome = false := rfl

end NumericalAdapters.Enclosure.Tests

/-- info: 'NumericalAdapters.Enclosure.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Enclosure.sound

/-- info: 'NumericalAdapters.Enclosure.add_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Enclosure.add_sound

/-- info: 'NumericalAdapters.Enclosure.mul_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Enclosure.mul_sound

/-- info: 'NumericalAdapters.Enclosure.div_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Enclosure.div_sound

/-- info: 'NumericalAdapters.Enclosure.composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Enclosure.composed
