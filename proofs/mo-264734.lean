import OMAStatements.S_mo_264734

/-!
Direct bounds for Berk U.'s MathOverflow question 264734.
Sum inequalities for individual rows. Every nonconstant row differs
from the anchor somewhere. Among three Boolean entries either zero or
two pairs disagree. For the last bound the two pairs separately cap
the possible numbers of all-one and all-zero rows.
-/

open OMA.S_mo_264734

private def mismatch (x y : Bool) : ℕ := if x = y then 0 else 1

private def uniform {d : ℕ} (r : Fin d → Bool) : ℕ :=
  if ∀ j k, r j = r k then 1 else 0

private lemma anchor_bound {d : ℕ} (r : Fin d → Bool) (a : Fin d) :
    1 ≤ uniform r + ∑ j, mismatch (r a) (r j) := by
  by_cases h : ∀ j, r a = r j
  · have hc : ∀ j k, r j = r k := fun j k => (h j).symm.trans (h k)
    rw [uniform, if_pos hc]
    omega
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have hle := Finset.single_le_sum (f := fun k => mismatch (r a) (r k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [mismatch, if_neg hj] at hle ⊢
    omega

private lemma triple_bound {d : ℕ} (r : Fin d → Bool) (a b c : Fin d) :
    2 * uniform r + mismatch (r a) (r b) + mismatch (r b) (r c) +
      mismatch (r c) (r a) ≤ 2 := by
  by_cases h : ∀ j k, r j = r k
  · simp only [uniform, if_pos h, mismatch, if_pos (h a b), if_pos (h b c),
      if_pos (h c a), mul_one, add_zero, le_refl]
  · simp only [uniform, if_neg h, mul_zero, zero_add]
    cases r a <;> cases r b <;> cases r c <;> decide

private lemma pair_bound {d : ℕ} (r : Fin d → Bool) (a b u v : Fin d) :
    2 * uniform r + mismatch (r a) (r b) + mismatch (r u) (r v) +
      (r u).toNat + (r v).toNat ≤ 2 + (r a).toNat + (r b).toNat := by
  by_cases h : ∀ j k, r j = r k
  · simp only [uniform, if_pos h, mismatch, if_pos (h a b), if_pos (h u v), mul_one, add_zero]
    rw [h b a, h u a, h v a]
  · simp only [uniform, if_neg h, mul_zero, zero_add]
    cases r a <;> cases r b <;> cases r u <;> cases r v <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_264734.main := by
  intro n d X
  refine ⟨fun a => ?_, fun a b c => ?_, fun a b u v => ?_⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => anchor_bound (X i) a)
    rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j => mismatch (X i a) (X i j))] at h
    simpa [constantRows, distance, uniform, mismatch] using h
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => triple_bound (X i) a b c)
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_comm n 2, constantRows, distance, uniform, mismatch] using h
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pair_bound (X i) a b u v)
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_comm n 2, constantRows, distance, columnSum, uniform, mismatch] using h
