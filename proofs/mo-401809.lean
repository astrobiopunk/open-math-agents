import OMAStatements.S_mo_401809

/-!
Direct proof for Stanley Yao Xiao's MathOverflow question 401809 by
@astrobiopunk with Codex. Sources and related arguments are credited in the statement.
-/

open OMA.S_mo_401809 Filter

private theorem characterization (S : Set ℕ) :
    (∃ f, ProtoPrime S f) ↔ ∀ B : ℕ, ∃ s ∈ S, 1 < s ∧ B < s.minFac := by
  constructor
  · rintro ⟨f, hmono, hmem, hpair⟩ B
    -- Skip the first two positions so every remaining term has a prime divisor.
    have hbig (i : ℕ) : 1 < f (i + 2) :=
      lt_of_lt_of_le (by omega : 1 < i + 2) (hmono.id_le _)
    let q := fun i => (f (i + 2)).minFac
    have hinj : Function.Injective q := by
      intro i j heq
      by_contra hne
      have hp := Nat.minFac_prime (hbig i).ne'
      have hi : q i ∣ f (i + 2) := Nat.minFac_dvd _
      have hj : q i ∣ f (j + 2) := heq ▸ Nat.minFac_dvd _
      have hd := Nat.dvd_gcd hi hj
      rw [(hpair (show i + 2 ≠ j + 2 by omega)).gcd_eq_one] at hd
      exact hp.not_dvd_one hd
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (Set.infinite_range_of_injective hinj).exists_gt B
    exact ⟨_, hmem _, hbig i, hi⟩
  · intro h
    choose g hmem hbig hfac using h
    let f : ℕ → ℕ := Nat.rec (g 1) (fun _ last => g last)
    have hmono : StrictMono f := strictMono_nat_of_lt_succ fun i =>
      (hfac (f i)).trans_le (Nat.minFac_le (by have := hbig (f i); omega))
    have hpos (i : ℕ) : f i ≠ 0 := by
      cases i with
      | zero => exact (lt_trans Nat.zero_lt_one (hbig 1)).ne'
      | succ i => exact (lt_trans Nat.zero_lt_one (hbig (f i))).ne'
    have hcop {i j : ℕ} (hij : i < j) : (f i).Coprime (f j) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact (Nat.coprime_of_lt_minFac (hpos i)
        ((hmono.monotone (Nat.le_of_lt_succ hij)).trans_lt (hfac (f k)))).symm
    refine ⟨f, hmono, ?_, ?_⟩
    · intro i
      cases i with
      | zero => exact hmem 1
      | succ i => exact hmem (f i)
    · intro i j hij
      exact (lt_or_gt_of_ne hij).elim hcop (fun hji => (hcop hji).symm)

private theorem squareCount (X : ℕ) :
    countUpTo (Set.range primeSquare) X = X.sqrt.primeCounting := by
  classical
  have hset : (Finset.range (X + 1)).filter (· ∈ Set.range primeSquare) =
      (Nat.primesLE X.sqrt).image (fun p => p ^ 2) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Nat.mem_primesLE]
    constructor
    · rintro ⟨hlt, i, rfl⟩
      exact ⟨_, ⟨Nat.le_sqrt'.mpr (Nat.le_of_lt_succ hlt), Nat.prime_nth_prime i⟩, rfl⟩
    · rintro ⟨p, ⟨hle, hp⟩, rfl⟩
      refine ⟨Nat.lt_succ_of_le (Nat.le_sqrt'.mp hle), Nat.count Nat.Prime p, ?_⟩
      simp [primeSquare, Nat.nth_count hp]
  rw [countUpTo, hset, Finset.card_image_of_injective, Nat.primesLE_card_eq_primeCounting]
  intro p q h
  dsimp at h
  nlinarith

private theorem primeBounds : ∀ᶠ y : ℝ in atTop,
    (Real.log 2 / 2) * (y / Real.log y) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) ∧
    (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ (Real.log 4 + 1) * (y / Real.log y) := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2 / 8 by positivity)
  have ht : Tendsto (fun y : ℝ => y + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [ht.eventually hlog, Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop 8] with y hlo hup hy
  have hden : 0 < Real.log y := Real.log_pos (by linarith)
  have hl : Real.log (y + 2) ≤ Real.log 2 / 8 * (y + 2) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ y + 2)),
      abs_of_nonneg (by linarith : 0 ≤ y + 2)] using hlo
  constructor
  · apply le_trans _ (Chebyshev.pi_ge' (by linarith : 1 < y))
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hden]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) htwo.le]
  · simpa [mul_div_assoc] using hup

theorem OMA.solution : type_of% @OMA.S_mo_401809.main := by
  classical
  have hnth := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨characterization, ⟨?_, ?_, ?_⟩, ?_, squareCount, ?_⟩
  · intro i j hij
    have h := hnth hij
    dsimp [primeSquare]
    nlinarith
  · exact fun i => ⟨_, Or.inl rfl⟩
  · intro i j hij
    exact Nat.coprime_pow_primes 2 2 (Nat.prime_nth_prime i) (Nat.prime_nth_prime j)
      (hnth.injective.ne hij)
  · intro p hp
    constructor
    · rintro ⟨n, heq | heq⟩
      · exact False.elim ((Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)) (heq ▸ hp))
      · exact ⟨n, heq⟩
    · rintro ⟨n, heq⟩
      exact ⟨n, Or.inr heq⟩
  · simp_rw [squareCount]
    have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [ht.eventually primeBounds] with X h
    simp only [Function.comp_apply, Real.nat_floor_real_sqrt_eq_nat_sqrt,
      Real.log_sqrt (Nat.cast_nonneg X), div_div_eq_mul_div] at h
    constructor
    · convert h.1 using 1
      ring
    · convert h.2 using 1
      ring
