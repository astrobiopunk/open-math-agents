import OMAReductions.R_OeisA196698_conjecture_2_R1

/-! Endpoint bands for Charles R. Greathouse IV's zero-term conjecture
for Lei Zhou's sequence. A prime divisor of each candidate in the seed
row remains a divisor along the factorial progression. At the upper end
the strict endpoint inequality keeps the translated exponent positive. -/

namespace TernaryEndpointBands

private theorem shift {p i d : ℕ} (hp : p.Prime) (hi : 0 < i) (hd : p-1 ∣ d) :
    3^(i+d) ≡ 3^i [MOD p] := by
  by_cases eq : p = 3
  · subst p
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 3 (by omega : i+d ≠ 0))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 3 hi.ne')).symm
  · obtain ⟨l, rfl⟩ := hd
    have h := (Nat.ModEq.pow_card_sub_one_eq_one hp
      ((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm eq))).pow l
    rw [pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (3^i)).mul h

private theorem composite {s z L : ℕ} (hs : 1 < s) (bound : s ≤ L) (large : L < z)
    (transfer : ∀ p : ℕ, p.Prime → p ≤ L → z ≡ s [MOD p]) : ¬ z.Prime := by
  let p := s.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have small : p ≤ L := (Nat.minFac_le (by omega)).trans bound
  have dv := ((transfer p hp small).dvd_iff (dvd_refl p)).mpr (Nat.minFac_dvd s)
  intro hz
  have eq := (Nat.prime_dvd_prime_iff_eq hp hz).mp dv
  omega

private theorem four {a b A B L : ℕ} (seed : 2 ≤ a-b-1) (cap : a+b+1 ≤ L)
    (large : L < A-B-1)
    (res : ∀ p : ℕ, p.Prime → p ≤ L → A ≡ a [MOD p] ∧ B ≡ b [MOD p]) :
    (¬ (A+B+1).Prime ∧ ¬ (A+B-1).Prime) ∧
      (¬ (A-B+1).Prime ∧ ¬ (A-B-1).Prime) := by
  constructor <;> constructor
  · apply composite (s := a+b+1) (L := L) (by omega) cap (by omega)
    intro p hp small
    obtain ⟨ha, hb⟩ := res p hp small
    exact (ha.add hb).add (Nat.ModEq.refl 1)
  · apply composite (s := a+b-1) (L := L) (by omega) (by omega) (by omega)
    intro p hp small
    obtain ⟨ha, hb⟩ := res p hp small
    exact Nat.ModEq.sub (by omega) (by omega) (ha.add hb) (Nat.ModEq.refl 1)
  · apply composite (s := a-b+1) (L := L) (by omega) (by omega) (by omega)
    intro p hp small
    obtain ⟨ha, hb⟩ := res p hp small
    exact (Nat.ModEq.sub (by omega) (by omega) ha hb).add (Nat.ModEq.refl 1)
  · apply composite (s := a-b-1) (L := L) seed (by omega) large
    intro p hp small
    obtain ⟨ha, hb⟩ := res p hp small
    exact Nat.ModEq.sub (by omega) (by omega)
      (Nat.ModEq.sub (by omega) (by omega) ha hb) (Nat.ModEq.refl 1)

private theorem power_gap {j m : ℕ} (h : j < m) : 3 * 3^j ≤ 3^m := by
  simpa [pow_succ, Nat.mul_comm] using
    (Nat.pow_le_pow_right (by decide : 0 < 3) (show j+1 ≤ m by omega))

end TernaryEndpointBands

open TernaryEndpointBands

theorem OMA.solution : OMA.R_OeisA196698_conjecture_2_R1.H1 := by
  intro m t hm ht
  let L := 2 * 3^m + 2
  let d := t * L.factorial
  let n := m+d
  change ∀ k < n, (k < m ∨ n < k+m) → _
  intro k hk edge
  have seedLarge : 9 ≤ 3^m := Nat.pow_le_pow_right (by decide : 0 < 3) hm
  have twofac : 2 ∣ L.factorial := Nat.dvd_factorial (by decide) (by dsimp [L]; omega)
  have d2 : 2 ≤ d := by
    have pos := Nat.factorial_pos L
    have fac := Nat.le_of_dvd pos twofac
    dsimp [d]
    nlinarith [Nat.mul_le_mul_right L.factorial (show 1 ≤ t by omega)]
  have growth : 9 * 3^m ≤ 3^n := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show m+2 ≤ n by dsimp [n]; omega)
    simpa [pow_add, Nat.mul_comm] using h
  have top := power_gap hk
  have beyond : L < 3^n - 3^k - 1 := by dsimp [L]; omega
  have period (p : ℕ) (hp : p.Prime) (small : p ≤ L) : p-1 ∣ d := by
    apply dvd_mul_of_dvd_right _ t
    exact Nat.dvd_factorial (by have := hp.two_le; omega) (by omega)
  obtain ⟨j, hj, same⟩ : ∃ j < m, ∀ p : ℕ, p.Prime → p ≤ L → 3^k ≡ 3^j [MOD p] := by
    rcases edge with lo | hi
    · exact ⟨k, lo, fun _ _ _ => Nat.ModEq.refl _⟩
    · have pos : 0 < k-d := by dsimp [n] at hi; omega
      have eq : k = (k-d)+d := by omega
      refine ⟨k-d, by dsimp [n] at hk; omega, ?_⟩
      intro p hp small
      exact (congrArg (fun v : ℕ => Nat.ModEq p (3^v) (3^(k-d))) eq).mpr
        (shift hp pos (period p hp small))
  have jgap := power_gap hj
  apply four (a := 3^m) (b := 3^j) (L := L) (by omega) (by dsimp [L]; omega) beyond
  intro p hp small
  exact ⟨shift hp (by omega) (period p hp small), same p hp small⟩
