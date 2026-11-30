import OMAStatements.S_mo_277276

/-! Direct solution to WiFO215's question. The finite example uses edges of
the complete graph on five vertices as the left vertices of its incidence graph. -/

open Finset OMA.S_mo_277276

private theorem exchange_iff {l r : ℕ} (N : Fin l → Finset (Fin r))
    (S : Finset (Fin l)) {v : Fin l} (hv : v ∈ S) (u : Fin l) :
    (hood N ((insert u S).erase v)).card = (hood N S).card ↔
      (added N v u \ hood N S).card = (exclusive N S v \ added N v u).card := by
  let H := hood N (S.erase v)
  have hbefore : hood N S = N v ∪ H := by
    change S.biUnion N = N v ∪ (S.erase v).biUnion N
    conv_lhs => rw [← insert_erase hv, biUnion_insert]
  have hafter : hood N ((insert u S).erase v) = added N v u ∪ H := by
    by_cases h : u = v
    · subst u
      simp [added, H, erase_insert_eq_erase]
    · simp [added, h, hood, H, erase_insert_of_ne h]
  have hprivate : exclusive N S v = N v \ H := by
    ext y
    simp only [exclusive, mem_filter, H, hood, mem_sdiff, mem_biUnion, mem_erase]
    aesop
  rw [← card_sdiff_eq_card_sdiff_iff, hbefore, hafter, hprivate]
  have gain : (added N v u ∪ H) \ (N v ∪ H) = added N v u \ (N v ∪ H) := by
    ext y
    simp only [mem_sdiff, mem_union]
    tauto
  have loss : (N v ∪ H) \ (added N v u ∪ H) = (N v \ H) \ added N v u := by
    ext y
    simp only [mem_sdiff, mem_union]
    tauto
  rw [gain, loss]

private theorem double_count {l r dl dr : ℕ} (N : Fin l → Finset (Fin r))
    (S : Finset (Fin l)) (h : regular N dl dr) :
    S.card * dl ≤ (hood N S).card * dr := by
  apply card_mul_le_card_mul (fun v y => y ∈ N v)
  · intro v hv
    have eqN : (hood N S).bipartiteAbove (fun v y => y ∈ N v) v = N v := by
      ext y
      simp only [bipartiteAbove, mem_filter, hood, mem_biUnion]
      exact ⟨And.right, fun hy => ⟨⟨v, hv, hy⟩, hy⟩⟩
    rw [eqN, h.1 v]
  · intro y _
    rw [← h.2 y]
    apply card_le_card
    exact filter_subset_filter _ (subset_univ S)

private def incidence : Fin 10 → Finset (Fin 5) :=
  ![{0,1}, {0,2}, {0,3}, {0,4}, {1,2}, {1,3}, {1,4}, {2,3}, {2,4}, {3,4}]

theorem OMA.solution : type_of% @OMA.S_mo_277276.main := by
  refine ⟨?_, fun _ _ _ _ N S h => double_count N S h, ?_⟩
  · intro l r N S U
    rw [moves, card_filter, sum_product]
    apply sum_congr rfl
    intro v hv
    rw [card_filter]
    apply sum_congr rfl
    intro u _
    simp only [exchange_iff N S hv u]
  · refine ⟨incidence, {0,1,2}, {0,4,7}, {0,1,4}, ?_⟩
    unfold regular
    decide
