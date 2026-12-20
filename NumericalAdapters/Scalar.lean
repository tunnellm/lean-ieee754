import Mathlib.Data.Real.Basic

/-! Backend-independent finite decoding, guarded operation contracts, and
transfer for a separately rounded product followed by addition. Error relations
are parameters, so consumers can reuse their own numerical-analysis predicates. -/

namespace NumericalAdapters

universe u

/-- The scalar operations of an abstract analysis, with their evaluation order
specified by the consumer. These functions need not describe out-of-range IEEE values. -/
structure ScalarModel where
  add : ℝ → ℝ → ℝ
  mul : ℝ → ℝ → ℝ

/-- Per-operation conditions on the exact decoded operands. -/
structure ScalarGuards where
  add : ℝ → ℝ → Prop
  mul : ℝ → ℝ → Prop

/-- Stored scalar execution. A failed decoder denotes a nonfinite or otherwise
unsupported value; no numerical claim is made about that value. -/
structure ScalarExecution (α : Type u) where
  decode : α → Option ℝ
  add : α → α → α
  mul : α → α → α

/-- Numerical assumptions of the abstract proof, independent of a concrete representation. -/
structure ErrorOn (model : ScalarModel) (guards : ScalarGuards)
    (addError mulError : ℝ → ℝ → Prop) : Prop where
  add : ∀ x y, guards.add x y → addError (x + y) (model.add x y)
  mul : ∀ x y, guards.mul x y → mulError (x * y) (model.mul x y)

/-- Agreement with the abstract execution only on finite inputs satisfying the
operation's guard. This also proves that the operation result can be decoded. -/
structure RealizesOn {α : Type u} (exec : ScalarExecution α)
    (model : ScalarModel) (guards : ScalarGuards) : Prop where
  add : ∀ a b x y, exec.decode a = some x → exec.decode b = some y →
    guards.add x y → exec.decode (exec.add a b) = some (model.add x y)
  mul : ∀ a b x y, exec.decode a = some x → exec.decode b = some y →
    guards.mul x y → exec.decode (exec.mul a b) = some (model.mul x y)

/-- Two operations: first multiplication, then addition using the stored product. -/
def ScalarExecution.mulAdd {α : Type u} (exec : ScalarExecution α) (a b c : α) : α :=
  exec.add (exec.mul a b) c

def ScalarModel.mulAdd (model : ScalarModel) (x y z : ℝ) : ℝ :=
  model.add (model.mul x y) z

namespace RealizesOn

variable {α : Type u} {exec : ScalarExecution α} {model : ScalarModel}
  {guards : ScalarGuards} {addError mulError : ℝ → ℝ → Prop}

theorem transfer_add (hreal : RealizesOn exec model guards)
    (herr : ErrorOn model guards addError mulError)
    {a b : α} {x y : ℝ} (ha : exec.decode a = some x)
    (hb : exec.decode b = some y) (hg : guards.add x y) :
    ∃ r, exec.decode (exec.add a b) = some r ∧ addError (x + y) r :=
  ⟨model.add x y, hreal.add a b x y ha hb hg, herr.add x y hg⟩

theorem transfer_mul (hreal : RealizesOn exec model guards)
    (herr : ErrorOn model guards addError mulError)
    {a b : α} {x y : ℝ} (ha : exec.decode a = some x)
    (hb : exec.decode b = some y) (hg : guards.mul x y) :
    ∃ r, exec.decode (exec.mul a b) = some r ∧ mulError (x * y) r :=
  ⟨model.mul x y, hreal.mul a b x y ha hb hg, herr.mul x y hg⟩

/-- The addition guard is checked at the rounded product, preserving the schedule. -/
theorem mulAdd (hreal : RealizesOn exec model guards)
    {a b c : α} {x y z : ℝ}
    (ha : exec.decode a = some x) (hb : exec.decode b = some y)
    (hc : exec.decode c = some z) (hm : guards.mul x y)
    (hs : guards.add (model.mul x y) z) :
    exec.decode (exec.mulAdd a b c) = some (model.mulAdd x y z) := by
  exact hreal.add (exec.mul a b) c (model.mul x y) z
    (hreal.mul a b x y ha hb hm) hc hs

theorem transfer_mulAdd (hreal : RealizesOn exec model guards)
    (herr : ErrorOn model guards addError mulError)
    {a b c : α} {x y z : ℝ}
    (ha : exec.decode a = some x) (hb : exec.decode b = some y)
    (hc : exec.decode c = some z) (hm : guards.mul x y)
    (hs : guards.add (model.mul x y) z) :
    ∃ p r, exec.decode (exec.mul a b) = some p ∧
      exec.decode (exec.mulAdd a b c) = some r ∧
      mulError (x * y) p ∧ addError (p + z) r :=
  ⟨model.mul x y, model.mulAdd x y z, hreal.mul a b x y ha hb hm,
    hreal.mulAdd ha hb hc hm hs, herr.mul x y hm, herr.add (model.mul x y) z hs⟩

end RealizesOn
end NumericalAdapters
