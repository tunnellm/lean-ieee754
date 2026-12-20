import FP.IEEE.Environment

/-! Integer sources are interpreted mathematically before rounding.
A signed input uses two's complement. Width zero denotes the singleton zero. -/
namespace FP.IEEE

inductive IntegerKind where
  | unsigned | signed
  deriving DecidableEq

namespace IntegerKind
def value {w : ℕ} (kind : IntegerKind) (a : BitVec w) : ℤ :=
  match kind with
  | .unsigned => a.toNat
  | .signed => a.toInt

def lower (kind : IntegerKind) (w : ℕ) : ℤ :=
  match kind with
  | .unsigned => 0
  | .signed => if w = 0 then 0 else -2 ^ (w - 1)

def upper (kind : IntegerKind) (w : ℕ) : ℤ :=
  match kind with
  | .unsigned => 2 ^ w - 1
  | .signed => 2 ^ (w - 1) - 1

theorem bounds {w : ℕ} (kind : IntegerKind) (a : BitVec w) :
    kind.lower w ≤ kind.value a ∧ kind.value a ≤ kind.upper w := by
  cases kind with
  | unsigned =>
    have h : (a.toNat : ℤ) < 2 ^ w := by exact_mod_cast a.isLt
    simp only [lower, value, upper]
    omega
  | signed =>
    have h := BitVec.toInt_lt (x := a)
    have l := BitVec.le_toInt a
    simp only [lower, value, upper]
    split
    · subst w; simp [BitVec.eq_nil a]
    · omega

theorem endpoints (w : ℕ) (kind : IntegerKind) :
    (∃ a : BitVec w, kind.value a = kind.lower w) ∧
    (∃ a : BitVec w, kind.value a = kind.upper w) := by
  cases kind with
  | unsigned =>
    refine ⟨⟨0, by simp [value, lower]⟩, BitVec.allOnes w, ?_⟩
    simp [value, upper, Int.ofNat_sub Nat.one_le_two_pow]
  | signed =>
    refine ⟨⟨BitVec.intMin w, ?_⟩, BitVec.intMax w, by simp [value, upper]⟩
    by_cases h : w = 0
    · subst w; simp [value, lower, BitVec.toInt_zero_length]
    · simp [value, lower, h, BitVec.toInt_intMin_of_pos (Nat.pos_of_ne_zero h)]

end IntegerKind

end FP.IEEE
