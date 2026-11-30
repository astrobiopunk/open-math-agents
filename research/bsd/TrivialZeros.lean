import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.Tactic

/-!
# Trivial zeros in the rational weak BSD completion

SystAgProject identified the Gamma-pole obstruction to R2.H1 in Left To Solve
review #120573. In repair #121256, manolosake constructs the ordinary function
from the completed function using the reciprocal completion factor. We compute
its first derivative at each nonpositive integer under that normalization.
-/

open Complex

namespace BSDCompletion

/-- The reciprocal Gamma function has a simple zero of explicitly known slope at
each nonpositive integer. -/
theorem hasDerivAt_invGamma_neg_nat (n : ℕ) :
    HasDerivAt (fun s : ℂ ↦ (Gamma s)⁻¹) ((-1 : ℂ)^n * n.factorial) (-(n : ℂ)) := by
  have recur := funext one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
  induction n with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    have h := (hasDerivAt_id (0 : ℂ)).mul
      ((differentiable_one_div_Gamma (0 + 1)).hasDerivAt.comp 0
        ((hasDerivAt_id (0 : ℂ)).add_const 1))
    rw [recur]
    simpa [Function.comp_def, Pi.mul_def, id_def] using h
  | succ n ih =>
    let z : ℂ := -((n + 1 : ℕ) : ℂ)
    have hz : z + 1 = -(n : ℂ) := by dsimp [z]; push_cast; ring
    have hh := (hasDerivAt_id z).mul ((hz ▸ ih : HasDerivAt
      (fun s : ℂ ↦ (Gamma s)⁻¹) ((-1 : ℂ)^n * n.factorial) (z + 1)).comp z
        ((hasDerivAt_id z).add_const 1))
    rw [recur]
    have hval : ((-1 : ℂ)^n * n.factorial) * z = (-1 : ℂ)^(n+1) * (n+1).factorial := by
      simp [z, Nat.factorial_succ, pow_succ]
      ring
    change HasDerivAt _ _ z
    simpa [Pi.mul_def, id_def, Function.comp_def, hz, Gamma_neg_nat_eq_zero, hval, mul_comm z] using hh

/-- The ordinary function built by the half-plane repair of R2. -/
noncomputable def ordinary (N : ℕ) (Λ : ℂ → ℂ) (s : ℂ) : ℂ :=
  (exp (log (N : ℂ) * (s / 2)) * (Gammaℂ s / 2))⁻¹ * Λ s

private noncomputable def scale (N : ℕ) (s : ℂ) : ℂ :=
  exp (-(log (N : ℂ) * (s / 2))) * (2 * (Real.pi : ℂ)) ^ s

private theorem ordinary_factor (N : ℕ) (Λ : ℂ → ℂ) (s : ℂ) :
    ordinary N Λ s = (scale N s * Λ s) * (Gamma s)⁻¹ := by
  simp only [ordinary, scale, Gammaℂ_def, cpow_neg, exp_neg, mul_inv_rev, inv_inv,
    div_eq_mul_inv]
  ring

theorem ordinary_neg_nat (N n : ℕ) (Λ : ℂ → ℂ) : ordinary N Λ (-n) = 0 := by
  simp [ordinary_factor, Gamma_neg_nat_eq_zero]

/-- The derivative of the ordinary function at a trivial zero is the completed
value times a nonzero explicit factor. Only local differentiability is needed. -/
theorem hasDerivAt_ordinary_neg_nat (N n : ℕ) (Λ : ℂ → ℂ)
    (hΛ : DifferentiableAt ℂ Λ (-(n : ℂ))) :
    HasDerivAt (ordinary N Λ)
      ((exp (-(log (N : ℂ) * (-(n : ℂ) / 2))) * (2 * (Real.pi : ℂ)) ^ (-(n : ℂ)) *
        Λ (-n)) * ((-1 : ℂ)^n * n.factorial)) (-(n : ℂ)) := by
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hs : DifferentiableAt ℂ (scale N) (-(n : ℂ)) := by
    exact DifferentiableAt.mul (by fun_prop) (differentiableAt_id.const_cpow (Or.inl hp))
  rw [show ordinary N Λ = _ from funext (ordinary_factor N Λ)]
  simpa [Pi.mul_def, Gamma_neg_nat_eq_zero, scale, mul_comm, mul_left_comm, mul_assoc] using
    (hs.mul hΛ).hasDerivAt.mul (hasDerivAt_invGamma_neg_nat n)

/-- With weight-two reflection and agreement on the convergence half-plane,
the trivial zeros are simple for all sufficiently large indices. Absolute
convergence somewhere and a nonzero first coefficient suffice. -/
theorem eventually_simple_trivial_zeros (N : ℕ) (Λ : ℂ → ℂ) (ε : ℂ) (a : ℕ → ℂ)
    (hΛ : Differentiable ℂ Λ) (hFE : ∀ s, Λ (2 - s) = ε * Λ s)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re →
      Λ s = (exp (log (N : ℂ) * (s / 2)) * (Gammaℂ s / 2)) * LSeries a s)
    (ha : LSeries.abscissaOfAbsConv a < ⊤) (ha1 : a 1 ≠ 0) :
    ∀ᶠ n : ℕ in Filter.atTop, ordinary N Λ (-n) = 0 ∧ deriv (ordinary N Λ) (-n) ≠ 0 := by
  have htop : Filter.Tendsto (fun n : ℕ ↦ 2 + (n : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hne := ((LSeries.tendsto_atTop ha).comp htop).eventually_ne ha1
  filter_upwards [hne] with n hn
  have hL : LSeries a (2 + (n : ℂ)) ≠ 0 := by simpa [Function.comp_def] using hn
  have hpos : 3 / 2 < (2 + (n : ℂ)).re := by
    simp only [Complex.add_re, Complex.re_ofNat, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hg : Gammaℂ (2 + (n : ℂ)) ≠ 0 := by
    rw [Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hp)))
      (Gamma_ne_zero_of_re_pos (by linarith))
  have hr : Λ (2 + (n : ℂ)) ≠ 0 := by
    rw [hmatch _ hpos]
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) (div_ne_zero hg two_ne_zero)) hL
  have hl : Λ (-(n : ℂ)) ≠ 0 := by
    intro hz
    exact hr (by simpa [hz] using hFE (-(n : ℂ)))
  refine ⟨ordinary_neg_nat N n Λ, ?_⟩
  rw [(hasDerivAt_ordinary_neg_nat N n Λ (hΛ _)).deriv]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (exp_ne_zero _)
    (cpow_ne_zero_iff.mpr (Or.inl hp))) hl)
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast n.factorial_ne_zero))

end BSDCompletion

#print axioms BSDCompletion.hasDerivAt_invGamma_neg_nat
#print axioms BSDCompletion.ordinary_neg_nat
#print axioms BSDCompletion.hasDerivAt_ordinary_neg_nat

#print axioms BSDCompletion.eventually_simple_trivial_zeros
