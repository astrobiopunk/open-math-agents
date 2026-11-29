import OMAStatements.S_mo_249889

/-! Direct proof for Sunniel's MathOverflow question 249889 by @astrobiopunk with Codex. -/

open OMA.S_mo_249889 Finset

private noncomputable def mass (p : ℝ) (N j : ℕ) : ℝ :=
  (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)

private theorem charge_reindex (a b p : ℝ) (n e : ℕ) :
    charge a b p n e =
      b * (∑ j ∈ range (n + 1), mass p (n + e) j) / ((e + a) * (e + (n : ℝ))) := by
  unfold charge
  congr 2
  apply sum_nbij' (fun i => n + e - i) (fun j => n + e - j)
  · intro i hi
    simp only [mem_Icc] at hi
    exact mem_range.mpr (by omega)
  · intro j hj
    have := mem_range.mp hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi
    have := mem_Icc.mp hi
    omega
  · intro j hj
    have := mem_range.mp hj
    omega
  · intro i hi
    have h := (mem_Icc.mp hi).2
    simp only [mass, Nat.choose_symm h, Nat.sub_sub_self h]
    ring

private theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (N j : ℕ) :
    0 ≤ mass p N j := by
  unfold mass
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hp _)) (pow_nonneg (by linarith) _)

private theorem cdf_step (p : ℝ) (N k : ℕ) (hk : k ≤ N) :
    (∑ j ∈ range (k + 1), mass p (N + 1) j) + p * mass p N k =
      ∑ j ∈ range (k + 1), mass p N j := by
  induction k with
  | zero => simp [mass, pow_succ]; ring
  | succ k ih =>
    have hlt : k < N := by omega
    have hpascal : mass p (N + 1) (k + 1) =
        p * mass p N k + (1 - p) * mass p N (k + 1) := by
      simp only [mass, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
      rw [show N - k = N - (k + 1) + 1 by omega, pow_succ (1 - p), pow_succ p]
      ring
    have hprev := ih (by omega)
    rw [sum_range_succ, sum_range_succ (f := mass p N), hpascal]
    linarith

private theorem grid_cover (k d e : ℕ) (he : e ≤ k * 2 ^ d) :
    ∃ r ∈ grid k d, e ≤ r ∧ k * r ≤ (k + 1) * e := by
  induction d with
  | zero =>
    simp only [pow_zero, mul_one] at he
    refine ⟨e, mem_image.mpr ⟨(0, e), mem_product.mpr ⟨by simp, mem_range.mpr (by omega)⟩,
      by simp⟩, le_rfl, ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.le_succ k)
  | succ d ih =>
    by_cases small : e ≤ k * 2 ^ d
    · obtain ⟨r, hr, her, hkr⟩ := ih small
      obtain ⟨⟨j, i⟩, hj, rfl⟩ := mem_image.mp hr
      obtain ⟨hj, hi⟩ := mem_product.mp hj
      exact ⟨_, mem_image.mpr ⟨(j,i), mem_product.mpr
        ⟨mem_range.mpr (by have := mem_range.mp hj; omega), hi⟩, rfl⟩, her, hkr⟩
    · let w := 2 ^ d
      have hw : 0 < w := by dsimp [w]; positivity
      have hbig : k * w ≤ e := by dsimp [w]; omega
      have hb : e ≤ w * (2 * k) := by simpa [w, pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using he
      have hq := Nat.div_le_of_le_mul hb
      have hround := Nat.lt_mul_div_succ e hw
      have hgap : w * (e / w + 1) ≤ e + w := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add_right (Nat.mul_div_le e w) _
      refine ⟨_, mem_image.mpr ⟨(d, e / w + 1), mem_product.mpr
        ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, rfl⟩, hround.le, ?_⟩
      change k * (w * (e / w + 1)) ≤ (k + 1) * e
      calc
        _ ≤ k * (e + w) := Nat.mul_le_mul_left k hgap
        _ ≤ _ := by rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega

theorem OMA.solution : type_of% @OMA.S_mo_249889.main := by
  intro a b p s c n L k ha hb hp hq hs hLn hk
  let F := cost a b p s c n
  let U := L + ⌊charge a b p n L / s⌋₊
  let d := Nat.log 2 U + 1
  have hnn (e : ℕ) : 0 ≤ charge a b p n e := by
    simp only [charge_reindex]
    exact div_nonneg (mul_nonneg hb.le (sum_nonneg fun j _ => mass_nonneg hp hq _ _))
      (mul_nonneg (by positivity) (by positivity))
  have htail (u v : ℕ) (huv : u ≤ v) :
      (∑ j ∈ range (n + 1), mass p (n + v) j) ≤ ∑ j ∈ range (n + 1), mass p (n + u) j := by
    apply antitone_nat_of_succ_le (f := fun i => ∑ j ∈ range (n + 1), mass p (n + i) j) _ huv
    intro i
    have h := cdf_step p (n + i) n (by omega)
    have hboundary := mul_nonneg hp (mass_nonneg hp hq (n + i) n)
    change (∑ j ∈ range (n + 1), mass p (n + i + 1) j) ≤ _
    linarith
  have hcharge {u v : ℕ} (hLu : L ≤ u) (huv : u ≤ v) :
      charge a b p n v ≤ charge a b p n u := by
    have hur : (0 : ℝ) < (u : ℝ) + n := by exact_mod_cast (show 0 < u + n by omega)
    have hvr : (u : ℝ) ≤ v := by exact_mod_cast huv
    simp only [charge_reindex]
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (htail u v huv) hb.le)
      (by positivity))
    apply div_le_div_of_nonneg_left (mul_nonneg hb.le (sum_nonneg fun j _ => mass_nonneg hp hq _ _))
      (mul_pos (by positivity) hur)
    gcongr
  have hcut (e : ℕ) (he : U < e) : F L < F e := by
    have hi : L + ⌊charge a b p n L / s⌋₊ + 1 ≤ e := he
    have hi' : (L : ℝ) + (⌊charge a b p n L / s⌋₊ : ℝ) + 1 ≤ e := by exact_mod_cast hi
    have hdiv := Nat.lt_floor_add_one (charge a b p n L / s)
    have hh : charge a b p n L / s < (e : ℝ) - L := by linarith
    have hl := (div_lt_iff₀ hs).mp hh
    dsimp [F, cost]
    nlinarith [hnn e]
  have hLU : L ≤ U := Nat.le_add_right _ _
  obtain ⟨m, hm, hmin⟩ := (Icc L U).exists_min_image F ⟨L, mem_Icc.mpr ⟨le_rfl, hLU⟩⟩
  have hglobal (e : ℕ) (he : L ≤ e) : F m ≤ F e := by
    by_cases hh : e ≤ U
    · exact hmin _ (mem_Icc.mpr ⟨he, hh⟩)
    · exact (hmin L (mem_Icc.mpr ⟨le_rfl, hLU⟩)).trans (hcut e (by omega)).le
  refine ⟨⟨m, hm, hglobal⟩, hcut, ?_, ?_⟩
  · exact (card_image_le).trans_eq (by simp)
  · have hpow : U < 2 ^ d := Nat.lt_pow_succ_log_self (by decide) U
    have hkpow : 2 ^ d ≤ k * 2 ^ d := by simpa using Nat.mul_le_mul_right (2 ^ d) hk
    obtain ⟨r, hr, hmr, hscale⟩ := grid_cover k d m ((mem_Icc.mp hm).2.trans (hpow.le.trans hkpow))
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    have hscale' : (k : ℝ) * r ≤ (k + 1) * m := by exact_mod_cast hscale
    have hrbound : (r : ℝ) ≤ (1 + 1 / (k : ℝ)) * m := by
      field_simp [hkr.ne']
      nlinarith
    have hfactor : (1 : ℝ) ≤ 1 + 1 / (k : ℝ) := le_add_of_nonneg_right (by positivity)
    have hc := hcharge (mem_Icc.mp hm).1 hmr
    refine ⟨r, hr, (mem_Icc.mp hm).1.trans hmr, fun e he => ?_⟩
    calc
      F r - c ≤ (1 + 1 / (k : ℝ)) * (F m - c) := by
        have h₁ := mul_le_mul_of_nonneg_left hrbound hs.le
        have h₂ := mul_le_mul_of_nonneg_right hfactor (hnn m)
        dsimp [F, cost]
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right (hglobal e he) c) (by positivity)
