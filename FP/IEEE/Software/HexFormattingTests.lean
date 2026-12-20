import FP.IEEE.Software.HexFormatting

namespace FP.IEEE.Software.HexTests

private def show32 (m : RoundingMode) (n : ℕ) (w : fp32.Word) :=
  let r := formatHex32 m (some n) w
  (r.value, r.flags .inexact, r.flags .overflow)

example : show32 .nearestEven 0 0x3fc00000 = ("0x2.p0",true,false) ∧
    show32 .towardNegative 0 0x3fc00000 = ("0x1.p0",true,false) ∧
    show32 .towardPositive 0 0xbfc00000 = ("-0x1.p0",true,false) ∧
    show32 .towardZero 0 0xbfc00000 = ("-0x1.p0",true,false) ∧
    show32 .nearestAway 0 0xbfc00000 = ("-0x2.p0",true,false) := by decide +kernel

example : show32 .nearestEven 1 0x3f840000 = ("0x1.0p0",true,false) ∧
    show32 .nearestAway 1 0x3f840000 = ("0x1.1p0",true,false) ∧
    show32 .nearestEven 1 0x7f7fffff = ("0x2.0p127",true,false) ∧
    show32 .towardZero 1 0x7f7fffff = ("0x1.fp127",true,false) := by decide +kernel

example : (formatHex64 .nearestEven none 1).value = "0x1.0000000000000p-1074" ∧
    (formatHex32 .towardNegative none 0x80000000).value = "-0x0.000000p-149" ∧
    (formatHex64 .nearestEven none 0xfff0000000000000).value = "-inf" ∧
    (formatHex32 .nearestEven none 0x7fc0002a).value = "nan(42)" := by decide +kernel

example : let r := formatHex64 .nearestEven none 0xfff000000000002a
    r.value = "-snan(42)" ∧ r.flags .invalid = false ∧
    (parseHex64 .nearestEven r.value).map (fun x => (x.value.toNat, x.flags .invalid)) =
      some (0xfff800000000002a,true) := by decide +kernel

example (m r : RoundingMode) (w : fp32.Word) (h : fp32.IsFinite w) :
    parseHex32 r (formatHex32 m none w).value = some (Result.pure w) :=
  (formatHex_exact fp32 m w r h).2

example (m r : RoundingMode) (w : fp64.Word) (h : fp64.IsFinite w) :
    parseHex64 r (formatHex64 m none w).value = some (Result.pure w) :=
  (formatHex_exact fp64 m w r h).2

end FP.IEEE.Software.HexTests

/-- info: 'FP.IEEE.Software.Hex.leading_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.Hex.leading_bounds

/-- info: 'FP.IEEE.Software.Hex.selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.Hex.selection

/-- info: 'FP.IEEE.Software.Hex.digits_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.Hex.digits_bounds

/-- info: 'FP.IEEE.Software.Hex.render_grammar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.Hex.render_grammar

/-- info: 'FP.IEEE.Software.formatHex_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.formatHex_finite

/-- info: 'FP.IEEE.Software.formatHex_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.formatHex_special

/-- info: 'FP.IEEE.Software.formatHex_special_convert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.formatHex_special_convert

/-- info: 'FP.IEEE.Software.formatHex_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.formatHex_roundtrip

/-- info: 'FP.IEEE.Software.formatHex_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.formatHex_exact
