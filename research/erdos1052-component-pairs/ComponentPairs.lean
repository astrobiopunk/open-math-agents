import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1

/-!
The unitary divisor-sum product is classical (Subbarao and Warren, 1966).
We use the Lean balance and factorization lemmas in adammcarter's merged
reduction. The prefix can have any number of prime-power components.
-/

namespace UnitaryComponentPairs

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

/-- Remove two distinct prime-power components from the full unitary balance. -/
theorem remaining_balance {n p q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (P : Finset ℕ) (hp : p ∉ P) (hq : q ∉ P) (ne : p ≠ q)
    (support : n.primeFactors = insert p (insert q P)) :
    let x := p ^ n.factorization p
    let y := q ^ n.factorization q
    (∏ r ∈ P, (1 + r ^ n.factorization r)) * (1+x) * (1+y) =
      2 * (∏ r ∈ P, r ^ n.factorization r) * x * y := by
  dsimp only
  have fac := prod_primeFactors_pow_self (sum_udiv_of_isUnitaryPerfect perfect).1.ne'
  have bal := prod_eq_two_mul perfect
  have hp' : p ∉ insert q P := by simp [ne, hp]
  rw [support, Finset.prod_insert hp', Finset.prod_insert hq] at fac bal
  linear_combination bal + 2 * fac.symm

/-- Once M and S are fixed, this reversible divisor-pair equation determines
all completions. Here M is the prefix product and S its unitary divisor sum. -/
theorem completion_iff {M S x y : ℤ} (gap : 0 < 2*M-S) :
    S*(1+x)*(1+y) = 2*M*x*y ↔
      ((2*M-S)*x-S)*((2*M-S)*y-S) = 2*M*S := by
  constructor
  · intro bal
    linear_combination -(2*M-S)*bal
  · intro fac
    have zero : (2*M-S)*(S*(1+x)*(1+y)-2*M*x*y) = 0 := by
      linear_combination -fac
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (ne_of_gt gap))

/-- Positivity is essential: it gives a finite search through the positive
divisors of 2MS, with x and y recovered by the displayed linear equations. -/
theorem positive_pair {M S x y : ℤ} (hs : 0 < S) (hx : 0 < x) (hy : 0 < y)
    (bal : S*(1+x)*(1+y) = 2*M*x*y) :
    0 < 2*M-S ∧ ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u*v = 2*M*S ∧
      (2*M-S)*x = S+u ∧ (2*M-S)*y = S+v := by
  have left : ((2*M-S)*x-S)*y = S*(1+x) := by linear_combination -bal
  have right : ((2*M-S)*y-S)*x = S*(1+y) := by linear_combination -bal
  have hu : 0 < (2*M-S)*x-S := by
    apply pos_of_mul_pos_left (b := y) _ hy.le
    rw [left]
    positivity
  have hv : 0 < (2*M-S)*y-S := by
    apply pos_of_mul_pos_left (b := x) _ hx.le
    rw [right]
    positivity
  have gap : 0 < 2*M-S := pos_of_mul_pos_left (show 0 < (2*M-S)*x by omega) hx.le
  exact ⟨gap, _, _, hu, hv, (completion_iff gap).mp bal, by omega, by omega⟩

/-- At the prefix 2, the only ordered odd components x ≤ y are 5 and 9. -/
theorem prefix_two {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (ord : x ≤ y)
    (ox : Odd x) (oy : Odd y) (bal : 3*(1+x)*(1+y) = 4*x*y) : x = 5 ∧ y = 9 := by
  obtain ⟨_, u, v, hu, hv, prod, ux, vy⟩ :=
    positive_pair (M := 2) (S := 3) (by decide) hx hy (by simpa using bal)
  norm_num at prod ux vy
  have bound : u ≤ 12 := by nlinarith [mul_nonneg hu.le (show 0 ≤ v-1 by omega)]
  obtain ⟨i, hi⟩ := ox
  obtain ⟨j, hj⟩ := oy
  interval_cases u <;> omega

end UnitaryComponentPairs
