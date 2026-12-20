import FloatLibNumericalAdapter.Observation

/-! Site-local exception conditions from exact operand witnesses, the delivered
word, and the supplier's primitive dyadic and rational status classifiers. -/
namespace NumericalAdapters.FloatLibBackend.Rich
open FloatLib FloatLib.Floats.Formats.BinaryInterchange
open Model
variable {F D : FloatFormat}

private def invalidOnly (b : Bool) : Numerics.IEEEStatus :=
  if b then { invalid := true } else Model.IEEEStatus.clear

private def product (a b : Numerics.Dyadic) : Numerics.Dyadic :=
  ⟨a.negative ^^ b.negative, a.significand * b.significand, a.exponent + b.exponent⟩

private def exceptional (x y : Model F) (invalid : Bool) :=
  invalidOnly (isSNaN x || isSNaN y || (!(isNaN x || isNaN y) && invalid))

def sumFlags (m : IEEERoundingMode) (x y w : Model F) : Numerics.IEEEStatus :=
  match toDyadic? x, toDyadic? y with
  | some a, some b => dyadicRoundingStatus F m (addDyadic a b) w
  | _, _ => exceptional x y (isInf x && isInf y && signBit x != signBit y)

def productFlags (m : IEEERoundingMode) (x y w : Model F) : Numerics.IEEEStatus :=
  match toDyadic? x, toDyadic? y with
  | some a, some b => dyadicRoundingStatus F m (product a b) w
  | _, _ => exceptional x y ((isInf x && isZero y) || (isInf y && isZero x))

def quotientFlags (m : IEEERoundingMode) (x y w : Model F) : Numerics.IEEEStatus :=
  match toDyadic? x, toDyadic? y with
  | some a, some b =>
    if b.significand == 0 then
      if a.significand == 0 then invalidOnly true else { divideByZero := true }
    else if a.significand == 0 then Model.IEEEStatus.clear
    else rationalRoundingStatusScaled F m (a.negative ^^ b.negative)
      a.significand b.significand (a.exponent - b.exponent) w
  | _, _ => exceptional x y (isInf x && isInf y)

def fusedFlags (m : IEEERoundingMode) (x y z w : Model F) : Numerics.IEEEStatus :=
  match toDyadic? x, toDyadic? y, toDyadic? z with
  | some a, some b, some c => dyadicRoundingStatus F m (addDyadic (product a b) c) w
  | _, _, _ =>
    let inf := isInf x || isInf y
    let zero := isZero x || isZero y
    let conflict := inf && !zero && isInf z && signBit z != (signBit x ^^ signBit y)
    invalidOnly (isSNaN x || isSNaN y || isSNaN z || (inf && zero) ||
      (!(isNaN x || isNaN y || isNaN z) && conflict))

def castFlags (m : IEEERoundingMode) (x : Model F) (w : Model D) : Numerics.IEEEStatus :=
  if hn : isNaN x then invalidOnly (isSNaN x || !isNaN w)
  else if hi : isInf x then
    if isInf w then Model.IEEEStatus.clear else { overflow := true, inexact := true }
  else dyadicRoundingStatus D m (finiteDyadic x
    (isFinite_eq_true_of_isNaN_eq_false_of_isInf_eq_false x
      (Bool.eq_false_iff.mpr hn) (Bool.eq_false_iff.mpr hi))) w

private def rootTiny (m : IEEERoundingMode) (d : Numerics.Dyadic) (w : Model F) : Bool :=
  let b := match m with
    | .nearestEven => underflowMidpoint F
    | .towardZero | .towardNegativeInfinity => minNormalDyadic F
    | .towardPositiveInfinity => underflowPredecessor F
  if isTinyAfterRounding w then true else
    match cmpDyadic {d with negative := false}
        ⟨false, b.significand * b.significand, b.exponent + b.exponent⟩ with
    | .lt => true
    | .eq => roundsAwayFromZero m false
    | .gt => false

def rootFlags (m : IEEERoundingMode) (x w : Model F) : Numerics.IEEEStatus :=
  if hn : isNaN x then invalidOnly (isSNaN x)
  else if isZero x then Model.IEEEStatus.clear
  else if signBit x then invalidOnly true
  else if hi : isInf x then Model.IEEEStatus.clear
  else
    let d := finiteDyadic x (isFinite_eq_true_of_isNaN_eq_false_of_isInf_eq_false x
      (Bool.eq_false_iff.mpr hn) (Bool.eq_false_iff.mpr hi))
    let inexact := !dyadicSquareRootIsExact d
    { inexact, underflow := rootTiny m d w && inexact }

theorem sum_flags (m : IEEERoundingMode) (x y : Model F) :
    (addWithStatus x y m).status = sumFlags m x y (addWithRounding m x y) := by
  unfold addWithStatus sumFlags
  cases toDyadic? x <;> cases toDyadic? y <;> rfl

theorem product_flags (m : IEEERoundingMode) (x y : Model F) :
    (mulWithStatus x y m).status = productFlags m x y (mulWithRounding m x y) := by
  unfold mulWithStatus productFlags
  cases toDyadic? x <;> cases toDyadic? y <;> rfl

theorem quotient_flags (m : IEEERoundingMode) (x y : Model F) :
    (divWithStatus x y m).status = quotientFlags m x y (divWithRounding m x y) := by
  rw [← divWithStatus_value]
  unfold divWithStatus quotientFlags
  cases toDyadic? x <;> cases toDyadic? y <;> try rfl
  dsimp only
  split_ifs <;> rfl

theorem fused_flags (m : IEEERoundingMode) (x y z : Model F) :
    (fmaWithStatus x y z m).status = fusedFlags m x y z (fmaWithRounding m x y z) := by
  unfold fmaWithStatus fusedFlags
  cases toDyadic? x <;> cases toDyadic? y <;> cases toDyadic? z <;> rfl

theorem root_flags (m : IEEERoundingMode) (x : Model F) :
    (sqrtWithStatus x m).status = rootFlags m x (sqrtWithRounding m x) := by
  unfold sqrtWithStatus rootFlags rootTiny
  dsimp only
  split_ifs <;> rfl

theorem cast_flags (m : IEEERoundingMode) (x : Model F) :
    (castWithStatus F D x m).status = castFlags m x (castWithRounding F D x m) := by
  unfold castWithStatus castFlags
  dsimp only
  split_ifs <;> rfl

end NumericalAdapters.FloatLibBackend.Rich
