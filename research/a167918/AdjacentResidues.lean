import FormalConjectures.OEIS.«167918»
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Partial recurrence for Eva-Maria Zschorn's adjacent-prime sums.
Dirichlet's theorem gives arbitrarily late primes in each reduced class
modulo 4 or 6. Beyond the primes dividing the modulus there are only two
classes. An adjacent transition between them gives a divisible sum. -/

namespace ZschornAdjacentResidues

open OeisA167918

private theorem primes_infinite : (Set.ofPred Nat.Prime).Infinite :=
  fun h => Nat.not_bddAbove_setOfPred_prime h.bddAbove

private theorem late_class {q r : ℕ} (hq : q ≠ 0) (hr : r.Coprime q)
    (b : ℕ) : ∃ i > b, Nat.nth Nat.Prime i ≡ r [MOD q] := by
  obtain ⟨p, large, prime, residue⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (Nat.nth Nat.Prime b) hq hr
  have hit := Nat.nth_count prime
  exact ⟨Nat.count Nat.Prime p, (Nat.nth_lt_nth primes_infinite).mp (hit.symm ▸ large),
    hit.symm ▸ residue⟩

theorem recurrent {q : ℕ} (hq : q = 4 ∨ q = 6) (b : ℕ) :
    ∃ k > b, q ∣ S k := by
  let p := Nat.nth Nat.Prime
  have positive : 0 < q := by omega
  have cop1 : (1 : ℕ).Coprime q := by simp
  have cop2 : (q-1).Coprime q := by rcases hq with rfl | rfl <;> decide
  obtain ⟨i, hi, left⟩ := late_class positive.ne' cop1 (max b 6)
  obtain ⟨j, hj, right⟩ := late_class positive.ne' cop2 i
  have types (t : ℕ) (ht : i ≤ t) : p t % q = 1 ∨ p t % q = q-1 := by
    have hp : (p t).Prime := Nat.nth_mem_of_infinite primes_infinite t
    have ge : t ≤ p t := (Nat.nth_strictMono primes_infinite).id_le t
    have h6 := Nat.le_max_right b 6
    have two : ¬ 2 ∣ p t := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
      omega
    have three : ¬ 3 ∣ p t := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
      omega
    rcases hq with rfl | rfl <;> omega
  by_contra missing
  have fixed (l : ℕ) : p (i+l) % q = 1 := by
    induction l with
    | zero =>
      simpa [p, Nat.ModEq, Nat.mod_eq_of_lt (show 1 < q by omega)] using left
    | succ l ih =>
      rcases types (i+l+1) (by omega) with same | other
      · exact same
      · exfalso
        apply missing
        refine ⟨i+l+1, by have := Nat.le_max_left b 6; omega, ?_⟩
        change q ∣ p (i+l) + p (i+l+1)
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, ih, other, show 1+(q-1) = q by omega, Nat.mod_self]
  have atj := fixed (j-i)
  rw [show i+(j-i)=j by omega] at atj
  have other : p j % q = q-1 := by
    simpa [p, Nat.ModEq, Nat.mod_eq_of_lt (show q-1 < q by omega)] using right
  omega

theorem divisors_recur {d : ℕ} (hd : d ∣ 4 ∨ d ∣ 6) (b : ℕ) :
    ∃ k > b, d ∣ S k := by
  rcases hd with h | h
  · obtain ⟨k, hk, divides⟩ := recurrent (q := 4) (Or.inl rfl) b
    exact ⟨k, hk, h.trans divides⟩
  · obtain ⟨k, hk, divides⟩ := recurrent (q := 6) (Or.inr rfl) b
    exact ⟨k, hk, h.trans divides⟩

end ZschornAdjacentResidues
