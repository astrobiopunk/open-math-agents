import FormalConjectures.OEIS.«109845»

/-! Amarnath Murthy's A109845, using Walter Kehowski's two polynomial
recurrences. From index 2 onward the residues modulo 77 alternate between
5 and 31. Neither residue is a square, cube, or fifth power modulo 77. -/

namespace MurthyPowerObstruction

open OeisA109845

theorem alternating (k : ℕ) :
    a (2*k+2) ≡ 5 [MOD 77] ∧ a (2*k+3) ≡ 31 [MOD 77] := by
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    let x := a (2*k+3)
    have hx : x ≡ 31 [MOD 77] := ih.2
    have lower : 31 ≤ x := by
      have residue : x % 77 = 31 := hx
      simpa [residue] using Nat.mod_le x 77
    have minus : x*x - (x+1) ≡ 5 [MOD 77] :=
      (Nat.ModEq.sub (by nlinarith : x+1 ≤ x*x) (by decide : 31+1 ≤ 31*31)
        (hx.mul hx) (hx.add (Nat.ModEq.refl 1))).trans (by decide)
    have evenIndex : (2*k+2)%2 = 0 := by omega
    have first : a (2*k+4) ≡ 5 [MOD 77] := by
      change (if (2*k+2)%2 = 0 then x*x-(x+1) else x*x+x+1) ≡ 5 [MOD 77]
      rwa [if_pos evenIndex]
    have oddIndex : (2*k+3)%2 ≠ 0 := by omega
    have second : a (2*k+5) ≡ 31 [MOD 77] := by
      change (if (2*k+3)%2 = 0 then _ else _) ≡ 31 [MOD 77]
      rw [if_neg oddIndex]
      exact (((first.mul first).add first).add (Nat.ModEq.refl 1)).trans (by decide)
    exact ⟨by simpa [Nat.mul_succ, Nat.add_assoc] using first,
           by simpa [Nat.mul_succ, Nat.add_assoc] using second⟩

private theorem residue_obstruction (r : Fin 77) :
    ∀ d ∈ ([2,3,5] : List ℕ), (r.val^d)%77 ≠ 5 ∧ (r.val^d)%77 ≠ 31 := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> revert r <;> decide +kernel

/-- No term from index two onward can have a power exponent divisible by 2, 3, or 5. -/
theorem excludes_exponent {n base e : ℕ} (hn : 2 ≤ n) (heq : a n = base^e) :
    ∀ d ∈ ([2,3,5] : List ℕ), ¬ d ∣ e := by
  intro d hd hdiv
  obtain ⟨t, ht⟩ := hdiv
  have eq : a n = (base^t)^d := by rwa [← pow_mul, Nat.mul_comm t d, ← ht]
  let r : Fin 77 := ⟨(base^t)%77, Nat.mod_lt _ (by decide)⟩
  have reduced : (base^t)^d ≡ r.val^d [MOD 77] :=
    (show base^t ≡ r.val [MOD 77] from (Nat.mod_modEq _ _).symm).pow d
  have obs := residue_obstruction r d hd
  obtain ⟨lo, hi⟩ := alternating ((n-2)/2)
  rcases (show n = 2*((n-2)/2)+2 ∨ n = 2*((n-2)/2)+3 by omega) with h | h
  · rw [← h, eq] at lo
    exact obs.1 (reduced.symm.trans lo)
  · rw [← h, eq] at hi
    exact obs.2 (reduced.symm.trans hi)

end MurthyPowerObstruction
