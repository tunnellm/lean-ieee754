import FP.IEEE.Software.ExceptionAudit

/-! The differential test evaluates FP's software definitions on raw input words. -/
open FP.IEEE FP.IEEE.Interchange FP.IEEE.Software

/-- The textual protocol uses the SoftFloat flag bit layout. -/
private def flagMask (f : Flags) : Nat :=
  (if f .inexact then 1 else 0) + (if f .underflow then 2 else 0) +
  (if f .overflow then 4 else 0) + (if f .divideByZero then 8 else 0) +
  (if f .invalid then 16 else 0)

private def wordResult (r : Result (BitVec n)) : Nat × Nat :=
  (r.value.toNat, flagMask r.flags)

private def boolResult (r : Result Bool) : Nat × Nat :=
  (if r.value then 1 else 0, flagMask r.flags)

private def roundingMode : String → Option RoundingMode
  | "even" => some .nearestEven
  | "away" => some .nearestAway
  | "zero" => some .towardZero
  | "up" => some .towardPositive
  | "down" => some .towardNegative
  | _ => none

private def integerType : String → Option (IntegerKind × Nat)
  | "i32" => some (.signed, 32)
  | "i64" => some (.signed, 64)
  | "u32" => some (.unsigned, 32)
  | "u64" => some (.unsigned, 64)
  | _ => none

private def evaluate (I J : Interchange) [I.Valid] [I.IntegralRange] [J.Valid]
    (op : String) (m : RoundingMode) (x y z : Nat) : Option (Nat × Nat) := do
  let a := BitVec.ofNat I.width x
  let b := BitVec.ofNat I.width y
  let c := BitVec.ofNat I.width z
  match op with
  | "add" => return wordResult (add I m a b)
  | "sub" => return wordResult (sub I m a b)
  | "mul" => return wordResult (mul I m a b)
  | "div" => return wordResult (div I m a b)
  | "fma" => return wordResult (fma I m a b c)
  | "sqrt" => return wordResult (sqrt I m a)
  | "rem" => return wordResult (remainder I a b)
  | "round" => return wordResult (roundToIntegral I m a)
  | "round-exact" => return wordResult (roundToIntegralExact I m a)
  | "cast" => return wordResult (convert I J m a)
  | "eq" => return boolResult (Predicate.test .equal .quiet I I a b)
  | "eq-sig" => return boolResult (Predicate.test .equal .signaling I I a b)
  | "lt" => return boolResult (Predicate.test .less .quiet I I a b)
  | "lt-sig" => return boolResult (Predicate.test .less .signaling I I a b)
  | "le" => return boolResult (Predicate.test .lessEqual .quiet I I a b)
  | "le-sig" => return boolResult (Predicate.test .lessEqual .signaling I I a b)
  | "is-signaling" => return boolResult (Result.pure (isSignaling I a))
  | _ =>
    match op.splitOn "-" with
    | ["from", ty] =>
      let (kind, width) ← integerType ty
      return wordResult (fromBits I m kind (BitVec.ofNat width x))
    | ["to", ty] =>
      let (kind, width) ← integerType ty
      return wordResult (toBits I kind width m a)
    | ["to", ty, "exact"] =>
      let (kind, width) ← integerType ty
      return wordResult (toBitsExact I kind width m a)
    | _ => none

private def evaluateLine (line : String) : Option (Nat × Nat) := do
  match line.trimAscii.toString.splitOn " " with
  | [fmt, op, rounding, x, y, z] =>
    let m ← roundingMode rounding
    let a ← x.toNat?
    let b ← y.toNat?
    let c ← z.toNat?
    match fmt with
    | "32" => evaluate fp32 fp64 op m a b c
    | "64" => evaluate fp64 fp32 op m a b c
    | _ => none
  | _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (word, flags) := evaluateLine line
      | throw (IO.userError s!"invalid differential input: {line}")
    output.putStrLn s!"{word} {flags}"

/-- info: 'FP.IEEE.Software.Audit.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.Audit.both

-- Check the output encoding on two distinct nonempty flag masks.
example : wordResult (div fp32 .nearestEven 0x3f800000 0) = (0x7f800000, 8) := by
  decide +kernel

example : wordResult (roundToIntegralExact fp64 .nearestAway 0x3fe0000000000000) =
    (0x3ff0000000000000, 1) := by
  decide +kernel
