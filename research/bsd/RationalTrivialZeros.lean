import research.bsd.TrivialZeros
import OMAProofs.P_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H1
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2

/-!
# The repaired BSD completion over ℚ

The hypotheses below are precisely the strong weight-two self-dual Mellin model
and its half-plane agreement from manolosake's proposed correction #121256.
The convergence theorem on the R1 branch is due to carterleffen and the
multiplicativity lemma used at coefficient one to paulogeyer. The reflection
calculation follows manolosake's R2 reduction. Run check.sh in this directory
to load the merged Left To Solve files under the import names above.
-/

open Complex

namespace BSDCompletion

/-- From a corrected completion witness for one rational elliptic curve, its
reconstructed ordinary L-function has simple zeros at all sufficiently negative
integers. The convergence and first-coefficient facts are discharged here. -/
theorem rational_eventually_simple_trivial_zeros (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (N : ℕ) (P : WeakFEPair ℂ) (hP : IsStrongFEPair P) (hk : P.k = 2) (hself : P.g = P.f)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re →
      P.Λ s = (exp (log (N : ℂ) * (s / 2)) * (Gammaℂ s / 2)) * E.LSeries s) :
    ∀ᶠ n : ℕ in Filter.atTop, ordinary N P.Λ (-n) = 0 ∧ deriv (ordinary N P.Λ) (-n) ≠ 0 := by
  apply eventually_simple_trivial_zeros N P.Λ P.ε ((↑) ∘ E.LFunction) hP.differentiable_Λ
  · intro s
    have h := P.functional_equation s
    rw [hk, hP.symm_Λ_eq, hself, ← hP.Λ_eq] at h
    simpa only [Complex.ofReal_ofNat, smul_eq_mul] using h
  · exact hmatch
  · have hs := BSDResearch.LSeriesSummable_of_three_halves_lt_re E
      (s := (2 : ℂ)) (by norm_num)
    exact lt_of_le_of_lt hs.abscissaOfAbsConv_le (by simp)
  · have h := (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2.isMultiplicative_LFunction E).1
    change (E.LFunction 1 : ℂ) ≠ 0
    rw [h]
    norm_num

end BSDCompletion

#print axioms BSDCompletion.rational_eventually_simple_trivial_zeros
