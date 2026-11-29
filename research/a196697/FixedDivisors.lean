import Lean

/-!
# Fixed divisors in the exponential candidates of A196697 and A196698

Lei Zhou introduced the two sequences. Charles R. Greathouse IV posed the
infinitely-many-zero-terms conjectures. This proof by @astrobiopunk with
OpenAI Codex applies to every base at least two and every positive modulus.
For a finite set of primes use their product as the modulus.
-/

namespace FixedDivisors

private theorem repeat_below (m : Nat) (f : Nat → Nat) (bounded : ∀ i, f i < m) :
    ∃ i j, i < j ∧ f i = f j := by
  induction m generalizing f with
  | zero => exact False.elim (Nat.not_lt_zero _ (bounded 0))
  | succ m ih =>
    by_cases repeated : ∃ i j, i < j ∧ f i = f j
    · exact repeated
    · by_cases top : ∃ i, f i = m
      · obtain ⟨i, hi⟩ := top
        have smaller (t : Nat) : f (i + 1 + t) < m := by
          have bound := bounded (i + 1 + t)
          have ne : f (i + 1 + t) ≠ m := fun eq =>
            repeated ⟨i, i + 1 + t, by omega, hi.trans eq.symm⟩
          omega
        obtain ⟨u, v, huv, equal⟩ := ih (fun t => f (i + 1 + t)) smaller
        exact ⟨i + 1 + u, i + 1 + v, by omega, equal⟩
      · apply ih f
        intro t
        have bound := bounded t
        have ne : f t ≠ m := fun eq => top ⟨t, eq⟩
        omega

theorem eventual_period (b M : Nat) (hM : 0 < M) :
    ∃ start period, 0 < period ∧ ∀ k ≥ start, b ^ (k + period) % M = b ^ k % M := by
  obtain ⟨i, j, hij, same⟩ := repeat_below M (fun k => b ^ k % M)
    (fun k => Nat.mod_lt _ hM)
  change b ^ i % M = b ^ j % M at same
  have extend (t : Nat) : b ^ (j + t) % M = b ^ (i + t) % M := by
    rw [Nat.pow_add, Nat.pow_add, Nat.mul_mod, Nat.mul_mod (b ^ i), same]
  refine ⟨i, j - i, by omega, ?_⟩
  intro k hk
  have lhs : k + (j - i) = j + (k - i) := by omega
  have rhs : k = i + (k - i) := by omega
  calc
    b ^ (k + (j - i)) % M = b ^ (j + (k - i)) % M := by rw [lhs]
    _ = b ^ (i + (k - i)) % M := extend (k - i)
    _ = b ^ k % M := by rw [← rhs]

private theorem dvd_difference {x y M : Nat} (same : x % M = y % M) : M ∣ x - y := by
  have dx := Nat.mod_add_div x M
  have dy := Nat.mod_add_div y M
  have eq : x - y = M * (x / M) - M * (y / M) := by omega
  exact eq ▸ Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

/-- For every sufficiently large upper exponent, every positive multiple of the period
that stays in the periodic tail yields two candidates avoiding every nontrivial divisor of M. -/
theorem surviving_pair (b M : Nat) (hb : 1 < b) (hM : 0 < M) :
    ∃ start period, 0 < period ∧ ∀ k ≥ start, ∀ steps, 0 < steps → ∀ p, 1 < p → p ∣ M →
      ¬ p ∣ (b ^ (k + steps * period) - b ^ k) - 1 ∧
      ¬ p ∣ (b ^ (k + steps * period) - b ^ k) + 1 := by
  obtain ⟨start, period, hperiod, periodic⟩ := eventual_period b M hM
  refine ⟨start, period, hperiod, ?_⟩
  intro k hk steps hsteps p hp divides
  have congruent (s : Nat) : b ^ (k + s * period) % M = b ^ k % M := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact (periodic _ (by omega)).trans ih
  have offset : 0 < steps * period := Nat.mul_pos hsteps hperiod
  let gap := b ^ (k + steps * period) - b ^ k
  have pos : 0 < gap := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hb (by omega))
  have hgap : p ∣ gap := Nat.dvd_trans divides (dvd_difference (congruent steps))
  have noOne : ¬ p ∣ 1 := fun h => (by omega : p ≠ 1) (Nat.eq_one_of_dvd_one h)
  constructor
  · intro left
    have h : p ∣ gap - (gap - 1) := Nat.dvd_sub hgap left
    rw [show gap - (gap - 1) = 1 by omega] at h
    exact noOne h
  · intro right
    exact noOne ((Nat.dvd_add_iff_right hgap).mpr right)

end FixedDivisors
