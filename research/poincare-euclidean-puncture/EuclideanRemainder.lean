import EuclideanPuncture
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# The remainder of a dense Euclidean chart

This is the classical one-end argument for Euclidean space. The exterior of
a ball is connected, and in a compact Hausdorff compactification every
neighborhood of a remainder point meets that exterior. For the classical
finite-remainder case see K. D. Magill Jr., *N-Point Compactifications* (1965).
-/

open Set Metric Topology

namespace EuclideanPuncture

private abbrev E := EuclideanSpace ℝ (Fin 3)

private theorem preconnected_exterior {r : ℝ} (hr : 0 < r) :
    IsPreconnected ((closedBall (0 : E) r)ᶜ) := by
  have hs := isPreconnected_sphere (E := E) (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) 0 1
  let scale : ℝ × E → E := fun z => z.1 • z.2
  have him : scale '' (Ioi r ×ˢ sphere (0 : E) 1) = (closedBall 0 r)ᶜ := by
    ext x
    constructor
    · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      have hnorm : ‖y‖ = 1 := by simpa using hy
      change ¬ dist (t • y) 0 ≤ r
      simpa [dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hr.trans ht), hnorm] using ht
    · intro hx
      have hnorm : r < ‖x‖ := by simpa using hx
      have hn := (hr.trans hnorm).ne'
      refine ⟨⟨‖x‖, ‖x‖⁻¹ • x⟩, ⟨hnorm, ?_⟩, ?_⟩
      · simp [norm_smul, hn]
      · simp [scale, smul_smul, hn]
  rw [← him]
  exact (isPreconnected_Ioi.prod hs).image scale
    (continuous_fst.smul continuous_snd).continuousOn

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- The complement of a dense open copy of real three-space is connected,
with no finiteness assumption on the complement. -/
theorem connected_euclidean_remainder {U : Set X} (ho : IsOpen U) (hd : Dense U)
    (chart : U ≃ₜ EuclideanSpace ℝ (Fin 3)) : IsConnected Uᶜ := by
  let f : E → X := fun x => (chart.symm x : X)
  have he : IsEmbedding f := IsEmbedding.subtypeVal.comp chart.symm.isEmbedding
  have hf : range f = U := by
    ext x
    exact ⟨fun ⟨t, ht⟩ => ht ▸ (chart.symm t).property,
      fun hx => ⟨chart ⟨x, hx⟩, congrArg Subtype.val (chart.symm_apply_apply ⟨x, hx⟩)⟩⟩
  constructor
  · by_contra! h
    have hu : U = univ := by simpa using h
    apply noncompact_univ E
    apply he.isCompact_iff.mpr
    rw [image_univ, hf, hu]
    exact isCompact_univ
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed ho.isClosed_compl]
  intro a b ha hb hab hdisj
  obtain ⟨V, W, hV, hW, haV, hbW, hVW⟩ := normal_separation ha hb hdisj
  have cover := hab.trans (union_subset_union haV hbW)
  have hK : (V ∪ W)ᶜ ⊆ range f := by
    rw [hf]
    exact compl_subset_comm.mp cover
  have compactK := he.isInducing.isCompact_preimage' (hV.union hW).isClosed_compl.isCompact hK
  obtain ⟨r, hr, hball⟩ := compactK.isBounded.subset_closedBall_lt 0 (0 : E)
  let T := f '' (closedBall (0 : E) r)ᶜ
  have hT : IsPreconnected T := (preconnected_exterior hr).image f he.continuous.continuousOn
  have hcover : T ⊆ V ∪ W := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hn
    exact hx (hball hn)
  have meets (O : Set X) (hO : IsOpen O) {p : X} (hp : p ∈ Uᶜ) (hpO : p ∈ O) :
      (O ∩ T).Nonempty := by
    let B := f '' closedBall (0 : E) r
    have hB : IsClosed B := ((isCompact_closedBall _ _).image he.continuous).isClosed
    have hpB : p ∉ B := fun ⟨t, _, ht⟩ => hp (hf ▸ (show p ∈ range f from ⟨t, ht⟩))
    obtain ⟨z, ⟨hzO, hzB⟩, hzU⟩ := hd.inter_open_nonempty (O ∩ Bᶜ)
      (hO.inter hB.isOpen_compl) ⟨p, hpO, hpB⟩
    rw [← hf] at hzU
    obtain ⟨t, rfl⟩ := hzU
    exact ⟨f t, hzO, t, fun ht => hzB ⟨t, ht, rfl⟩, rfl⟩
  rcases hT.subset_or_subset hV hW hVW hcover with h | h
  · left
    intro p hp
    apply (hab hp).resolve_right
    intro hpb
    obtain ⟨z, hzW, hzT⟩ := meets W hW hp (hbW hpb)
    exact Set.disjoint_left.mp hVW (h hzT) hzW
  · right
    intro p hp
    apply (hab hp).resolve_left
    intro hpa
    obtain ⟨z, hzV, hzT⟩ := meets V hV hp (haV hpa)
    exact Set.disjoint_left.mp hVW hzV (h hzT)

/-- A finite remainder is a singleton, so the chart recognizes the three-sphere. -/
theorem sphere_of_finite_euclidean_remainder {U : Set X} (hd : Dense U)
    (chart : U ≃ₜ EuclideanSpace ℝ (Fin 3)) (hfin : (Uᶜ).Finite) :
    ∃ p : X, Uᶜ = {p} ∧ Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have ho : IsOpen U := by simpa using hfin.isClosed.isOpen_compl
  have hc := connected_euclidean_remainder ho hd chart
  obtain ⟨p, hp⟩ := exists_eq_singleton_iff_nonempty_subsingleton.mpr
    ⟨hc.nonempty, hc.isPreconnected.isDiscrete_iff_subsingleton.mp hfin.isDiscrete⟩
  have hU : ({p} : Set X)ᶜ = U := by rw [← hp, compl_compl]
  exact ⟨p, hp, ⟨threeSphereOfEuclideanPuncture p ((Homeomorph.setCongr hU).trans chart)⟩⟩

end EuclideanPuncture
