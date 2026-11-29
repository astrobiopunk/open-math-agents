import Lean

/-!
# Arbitrarily long composite intervals for the Cuban-prime polynomial

For the indexing polynomial in OEIS A002407, translate the initial interval
by a multiple of the product of its values. Each translated value inherits
the corresponding original value as a proper divisor. This is the standard
elementary congruence argument for integer polynomials. The formalization
was prepared by @astrobiopunk with OpenAI Codex.
-/

namespace CubanPrimeIntervals

def value (k : Nat) : Nat := 3 * k * (k + 1) + 1

theorem cube_identity (k : Nat) : value k + k ^ 3 = (k + 1) ^ 3 := by
  unfold value
  grind

private def modulus : Nat → Nat
  | 0 => 1
  | n + 1 => modulus n * value (n + 1)

private theorem modulus_pos (n : Nat) : 0 < modulus n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (Nat.zero_lt_succ _)

private theorem divisor_of_modulus {i h : Nat} (hi : 0 < i) (upto : i ≤ h) :
    value i ∣ modulus h := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases eq : i = h + 1
    · subst i
      exact Nat.dvd_mul_left _ _
    · obtain ⟨u, hu⟩ := ih (by omega)
      exact ⟨u * value (h + 1), by simp [modulus, hu, Nat.mul_assoc]⟩

private theorem translate (i shift : Nat) :
    value (i + shift) = value i + shift * (3 * (2 * i + shift + 1)) := by
  unfold value
  grind

/-- Past any bound there is a block of the prescribed length in which
every polynomial value has a divisor strictly between one and the value. -/
theorem arbitrarily_long_composite_blocks (length bound : Nat) :
    ∃ first > bound, ∀ j < length, ∃ d, 1 < d ∧ d < value (first + j) ∧ d ∣ value (first + j) := by
  let shift := modulus length * (bound + 1)
  have hM := modulus_pos length
  have large : bound + 1 ≤ shift := by
    have h := Nat.mul_le_mul_right (bound + 1) (show 1 ≤ modulus length from hM)
    simpa [shift] using h
  refine ⟨shift + 1, by omega, ?_⟩
  intro j hj
  let i := j + 1
  have hi : 0 < i := Nat.zero_lt_succ _
  obtain ⟨q, hq⟩ := divisor_of_modulus hi (show i ≤ length by dsimp [i]; omega)
  have divides : value i ∣ shift := ⟨q * (bound + 1), by simp [shift, hq, Nat.mul_assoc]⟩
  have reorder : shift + 1 + j = i + shift := by dsimp [i]; omega
  rw [reorder, translate]
  refine ⟨value i, ?_, ?_, ?_⟩
  · have prod := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) hi) (Nat.zero_lt_succ i)
    exact Nat.succ_lt_succ prod
  · have factor := Nat.mul_pos (by decide : 0 < 3) (Nat.zero_lt_succ (2 * i + shift))
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (show 0 < shift by omega) factor)
  · exact Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_trans divides (Nat.dvd_mul_right _ _))

end CubanPrimeIntervals
