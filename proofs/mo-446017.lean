import OMAStatements.S_mo_446017

/-!
Direct answer to the coefficient question of Godzilla, MathOverflow 446017.
Formalization by @astrobiopunk with Codex. The recurrence for the rescaled
magnitudes removes the factorial growth from the denominator.
-/

open Filter
open scoped Topology

private noncomputable def scaled (K t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * t
  | n + 2 => K * scaled K t n + 2 * scaled K t (n + 1) / (n + 2)

private theorem scaled_bounds {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t) (n : ℕ) :
    0 < scaled K t n ∧ scaled K t n ≤ (K + 2 * t + 2) ^ n := by
  let C := K + 2 * t + 2
  have hC : 2 ≤ C := by dsimp [C]; linarith
  have hKC : K ≤ C := by dsimp [C]; linarith
  change 0 < scaled K t n ∧ scaled K t n ≤ C ^ n
  induction n using Nat.twoStepInduction with
  | zero => simp [scaled]
  | one =>
    simp only [scaled, pow_one]
    exact ⟨by linarith, by dsimp [C]; linarith⟩
  | more n h₀ h₁ =>
    rw [scaled]
    have hd : (0 : ℝ) < n + 2 := by positivity
    have hfrac : 2 * scaled K t (n + 1) / (n + 2) ≤ scaled K t (n + 1) := by
      apply (div_le_iff₀ hd).2
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h₁.1.le]
    constructor
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hK h₀.1.le) (div_pos (by linarith [h₁.1]) hd)
    · calc
        _ ≤ K * C ^ n + C ^ (n + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left h₀.2 hK) (hfrac.trans h₁.2)
        _ = (K + C) * C ^ n := by ring
        _ ≤ C ^ 2 * C ^ n := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
          nlinarith [mul_nonneg (sub_nonneg.mpr hC) (by linarith : 0 ≤ C)]
        _ = C ^ (n + 2) := by ring

private theorem roots_tendsto {a : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n : ℕ, |a n| ≤ C ^ n / ((n + 1).factorial : ℝ)) :
    Tendsto (fun n : ℕ => |a n| ^ ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro z hz
    exact Eventually.of_forall fun n => hz.trans_le (Real.rpow_nonneg (abs_nonneg _) _)
  · intro ε hε
    have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop (C / ε)
    filter_upwards [hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1), eventually_gt_atTop 0]
      with n h hn
    have hF : 0 < (n.factorial : ℝ) := by positivity
    have h₁ : C ^ n < (n.factorial : ℝ) * ε ^ n := by
      change (C / ε) ^ n / (n.factorial : ℝ) < 1 at h
      rw [div_lt_iff₀ hF, one_mul, div_pow, div_lt_iff₀ (pow_pos hε n)] at h
      exact h
    have h₂ : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    have hsmall : |a n| < ε ^ n := by
      apply (hb n).trans_lt
      apply (div_lt_iff₀ (by positivity)).2
      calc
        _ < _ := h₁
        _ ≤ ((n + 1).factorial : ℝ) * ε ^ n := mul_le_mul_of_nonneg_right h₂ (pow_nonneg hε.le n)
        _ = _ := mul_comm _ _
    have hr := Real.rpow_lt_rpow (abs_nonneg (a n)) hsmall
      (inv_pos.mpr (Nat.cast_pos.mpr hn : (0 : ℝ) < n))
    simpa only [Real.pow_rpow_inv_natCast hε.le hn.ne'] using hr

theorem OMA.solution : type_of% @OMA.S_mo_446017.main := by
  intro K t hK ht
  let b (n : ℕ) := scaled K t n / ((n + 1).factorial : ℝ)
  let a (n : ℕ) := (-1 : ℝ) ^ n * b n
  have hpos (n : ℕ) : 0 < b n := div_pos (scaled_bounds hK ht n).1 (by positivity)
  have habs (n : ℕ) : |a n| = b n := by simp [a, abs_mul, abs_of_pos (hpos n)]
  have hbound (n : ℕ) : |a n| ≤ (K + 2 * t + 2) ^ n / ((n + 1).factorial : ℝ) := by
    rw [habs]
    exact div_le_div_of_nonneg_right (scaled_bounds hK ht n).2 (by positivity)
  have hrec (n : ℕ) :
      ((n : ℝ) + 3) * (n + 2) * b (n + 2) = K * b n + 2 * b (n + 1) := by
    dsimp only [b]
    rw [scaled]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨a, ?_, ?_, ?_, ?_, hbound, roots_tendsto hbound, ?_⟩
  · norm_num [a, b, scaled]
  · norm_num [a, b, scaled, Nat.factorial_succ]
  · intro n
    dsimp only [a]
    rw [pow_add, pow_succ]
    linear_combination (-1 : ℝ) ^ n * hrec n
  · intro n
    change 0 < (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * b n)
    simpa only [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow] using hpos n
  · rw [habs, habs]
    norm_num [b, scaled, Nat.factorial_succ]
    field_simp
