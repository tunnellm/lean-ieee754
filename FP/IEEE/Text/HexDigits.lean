import FP.IEEE.Text.Lexical

namespace FP.IEEE.Text

def hexChar (i : Fin 16) : Char :=
  Char.ofNat (if i.val < 10 then 48 + i.val else 87 + i.val)

theorem hexChar_spec : ∀ i : Fin 16,
    Digit .hexadecimal (hexChar i) ∧ digitValue (hexChar i) = i.val := by decide +kernel

/-- Exactly n digits, most significant first, with leading zeros. -/
def hexDigits : ℕ → ℕ → List Char
  | 0, _ => []
  | n+1, k => hexDigits n (k/16) ++ [hexChar ⟨k%16, Nat.mod_lt _ (by decide)⟩]

@[simp] theorem hexDigits_length (n k : ℕ) : (hexDigits n k).length = n := by
  induction n generalizing k <;> simp_all [hexDigits]

theorem hexDigits_digits (n k : ℕ) : Digits .hexadecimal (hexDigits n k) := by
  induction n generalizing k with
  | zero => simp [Digits,hexDigits]
  | succ n ih =>
    intro c hc
    simp only [hexDigits, List.mem_append, List.mem_singleton] at hc
    rcases hc with h | rfl
    · exact ih _ _ h
    exact (hexChar_spec _).1

theorem hexDigits_value (n k : ℕ) (h : k < 16 ^ n) :
    digitsValue .hexadecimal (hexDigits n k) = k := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero] at h
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    rw [pow_succ] at h
    rw [hexDigits, digitsValue_append, ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)]
    simp only [Radix.base, List.length_singleton, pow_one, digitsValue, List.foldl_cons,
      List.foldl_nil, zero_mul, zero_add]
    rw [(hexChar_spec _).2]
    dsimp
    omega

end FP.IEEE.Text
