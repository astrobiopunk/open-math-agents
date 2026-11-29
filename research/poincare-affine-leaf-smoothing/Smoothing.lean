import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Local affine leaves and locally constant transverse fields

For the H2 statement in @skhakim's reduction 23488. The minimal-face argument
uses the finite closed-star neighborhood observation of the PoincareLib
contributors (FiniteFaceStarNeighborhood.lean). The ambient extension below
uses nearest points of a compact set and requires only metric topology.
-/

open Set Metric Filter Geometry
open scoped Topology ContDiff

namespace AffineLeafSmoothing

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m)

def starCarrier {m : ℕ} (K : SimplicialComplex ℝ (Space m))
    (s : Finset (Space m)) [DecidableEq (Space m)] : Set (Space m) :=
  ⋃ t ∈ {t | t ∈ K.faces ∧ s ∪ t ∈ K.faces}, convexHull ℝ (t : Set (Space m))

/-- At every carrier point, the input plane separates *all* nearby pairs. -/
theorem local_secants {m : ℕ} (K : SimplicialComplex ℝ (Space m))
    [DecidableEq (Space m)] (hfin : K.faces.Finite) (a : K.space)
    (L : Submodule ℝ (Space m))
    (h : ∀ s ∈ K.faces, (a : Space m) ∈ convexHull ℝ (s : Set (Space m)) →
      ∀ u ∈ starCarrier K s, ∀ v ∈ starCarrier K s, u - v ∈ L → u = v) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ K.space ∩ ball (a : Space m) r,
      ∀ v ∈ K.space ∩ ball (a : Space m) r, u - v ∈ L → u = v := by
  classical
  let incident := {s : Finset (Space m) | s ∈ K.faces ∧ (a : Space m) ∈ convexHull ℝ (s : Set (Space m))}
  have hne : incident.Nonempty := SimplicialComplex.mem_space_iff.mp a.property
  obtain ⟨s, hs, hmin⟩ := Set.exists_min_image incident Finset.card
    (hfin.subset (fun _ ht => ht.1)) hne
  have hsub {t} (ht : t ∈ incident) : s ⊆ t := by
    have hi : (a : Space m) ∈ convexHull ℝ ((s ∩ t : Finset _) : Set _) := by
      simpa only [Finset.coe_inter] using K.inter_subset_convexHull hs.1 ht.1 ⟨hs.2, ht.2⟩
    have hne' : (s ∩ t).Nonempty := by
      by_contra hn
      simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hi
    have hcard := hmin (s ∩ t) ⟨K.down_closed hs.1 Finset.inter_subset_left hne', hi⟩
    exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard) ▸ Finset.inter_subset_right
  let bad := {t : Finset (Space m) | t ∈ K.faces ∧ ¬ s ⊆ t}
  let D := ⋃ t ∈ bad, convexHull ℝ (t : Set (Space m))
  have hb : bad.Finite := hfin.subset fun _ ht => ht.1
  have hc : IsClosed D := (hb.isCompact_biUnion
    (fun t _ => t.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have ha : (a : Space m) ∉ D := by
    intro ha
    obtain ⟨t, ht, hat⟩ := mem_iUnion₂.mp ha
    exact ht.2 (hsub ⟨ht.1, hat⟩)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds ha)
  have near : K.space ∩ ball (a : Space m) r ⊆ starCarrier K s := by
    rintro y ⟨hy, hyr⟩
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.mp hy
    have hst : s ⊆ t := by
      by_contra hn
      exact hball hyr (mem_iUnion₂.mpr ⟨t, ⟨ht, hn⟩, hyt⟩)
    exact mem_iUnion₂.mpr ⟨t, ⟨ht, by simpa [Finset.union_eq_right.mpr hst] using ht⟩, hyt⟩
  exact ⟨r, hr, fun u hu v hv => h s hs.1 hs.2 u (near hu) v (near hv)⟩

/-- For general continuous input, finitely many ambient balls cover the
carrier. On each ball a single plane separates every carrier secant and its
projector stays within the prescribed tolerance of every input projector there. -/
theorem finite_transverse_models {m : ℕ} (K : SimplicialComplex ℝ (Space m))
    [DecidableEq (Space m)] (hfin : K.faces.Finite) (P₀ : K.space → Submodule ℝ (Space m))
    (hcont : Continuous (fun x : K.space => (P₀ x).starProjection))
    (hs : ∀ a : K.space, ∀ s ∈ K.faces, (a : Space m) ∈ convexHull ℝ (s : Set (Space m)) →
      ∀ u ∈ starCarrier K s, ∀ v ∈ starCarrier K s, u - v ∈ P₀ a → u = v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (centers : Finset K.space) (r : K.space → ℝ),
      K.space ⊆ ⋃ a ∈ centers, ball a.val (r a) ∧
      ∀ a ∈ centers, 0 < r a ∧
        (∀ x : K.space, x.val ∈ ball a.val (r a) →
          dist (P₀ x).starProjection (P₀ a).starProjection < ε) ∧
        ∀ u ∈ K.space ∩ ball a.val (r a), ∀ v ∈ K.space ∩ ball a.val (r a),
          u - v ∈ P₀ a → u = v := by
  classical
  have radii (a : K.space) : ∃ r : ℝ, 0 < r ∧
      (∀ x : K.space, x.val ∈ ball a.val r →
        dist (P₀ x).starProjection (P₀ a).starProjection < ε) ∧
      ∀ u ∈ K.space ∩ ball a.val r, ∀ v ∈ K.space ∩ ball a.val r,
        u - v ∈ P₀ a → u = v := by
    obtain ⟨s, hspos, hsep⟩ := local_secants K hfin a (P₀ a) (hs a)
    obtain ⟨d, hdpos, hd⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := a)) ε hε
    refine ⟨min d s, lt_min hdpos hspos, fun x hx => hd (lt_of_lt_of_le hx (min_le_left _ _)), ?_⟩
    have sub : K.space ∩ ball a.val (min d s) ⊆ K.space ∩ ball a.val s :=
      inter_subset_inter_right _ (ball_subset_ball (min_le_right _ _))
    exact fun u hu v hv => hsep u (sub hu) v (sub hv)
  choose r hr using radii
  have hc : IsCompact K.space := hfin.isCompact_biUnion fun t _ => t.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨centers, hcover⟩ := hc.elim_finite_subcover
    (fun a : K.space => ball a.val (r a)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩).1⟩)
  exact ⟨centers, r, hcover, fun a _ => hr a⟩

/-- A locally constant function on a compact subset has a locally constant
ambient germ at each point, with the prescribed value. -/
theorem extend_compact_germs {E F : Type*} [MetricSpace E] [Nonempty F]
    {C : Set E} (hc : IsCompact C) (f : C → F)
    (hl : ∀ a : C, ∀ᶠ b in 𝓝 a, f b = f a) :
    ∃ g : E → F, ∀ a : C, ∀ᶠ y in 𝓝 (a : E), g y = f a := by
  classical
  rcases C.eq_empty_or_nonempty with h | h
  · exact ⟨fun _ => Classical.arbitrary F, fun a => (h ▸ a.property : (a : E) ∈ (∅ : Set E)).elim⟩
  have nearest (y : E) : ∃ b : C, ∀ a : C, dist y b.val ≤ dist y a.val := by
    obtain ⟨b, hb, hmin⟩ := hc.exists_isMinOn h (continuous_const.dist continuous_id).continuousOn
    exact ⟨⟨b, hb⟩, fun a => hmin a.property⟩
  choose near hnear using nearest
  refine ⟨fun y => f (near y), fun a => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hl a)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨r / 2, half_pos hr, fun {y} hy => hball ?_⟩
  calc
    dist ((near y : C) : E) a.val ≤ dist (near y).val y + dist y a.val := dist_triangle _ _ _
    _ < r := by rw [dist_comm (near y).val y]; linarith [hnear y a]

/-- All the conclusions of H2 for input planes locally constant on the carrier.
The extension agrees with the input field there, including on distinct components. -/
theorem smoothing_of_locally_constant {m : ℕ} (K : SimplicialComplex ℝ (Space m))
    [DecidableEq (Space m)] (hfin : K.faces.Finite) (P₀ : K.space → Submodule ℝ (Space m))
    (hl : ∀ a : K.space, ∀ᶠ b in 𝓝 a, P₀ b = P₀ a)
    (hd : ∀ a : K.space, Module.finrank ℝ (P₀ a) + 3 = m)
    (hs : ∀ a : K.space, ∀ s ∈ K.faces, (a : Space m) ∈ convexHull ℝ (s : Set (Space m)) →
      ∀ u ∈ starCarrier K s, ∀ v ∈ starCarrier K s, u - v ∈ P₀ a → u = v) :
    ∃ (W : Set (Space m)) (P : Space m → Submodule ℝ (Space m)),
      IsOpen W ∧ K.space ⊆ W ∧ ContDiffOn ℝ ∞ (fun y => (P y).starProjection) W ∧
      (∀ y ∈ W, Module.finrank ℝ (P y) + 3 = m) ∧
      (∀ a : K.space, ∃ r : ℝ, 0 < r ∧ ∀ u ∈ K.space ∩ ball (a : Space m) r,
        ∀ v ∈ K.space ∩ ball (a : Space m) r, u - v ∈ P a.val → u = v) ∧
      (∀ y ∈ W, ∀ᶠ z in 𝓝 y, z - y ∈ P y → P z = P y) ∧
      ∀ a : K.space, P a.val = P₀ a := by
  have hc : IsCompact K.space := hfin.isCompact_biUnion fun t _ => t.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨P, hP⟩ := extend_compact_germs hc P₀ hl
  let W := {y : Space m | ∃ a : K.space, ∀ᶠ z in 𝓝 y, P z = P₀ a}
  have hopen : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨a, ha⟩
    filter_upwards [eventually_eventually_nhds.mpr ha] with z hz
    exact ⟨a, hz⟩
  refine ⟨W, P, hopen, fun y hy => ⟨⟨y, hy⟩, hP ⟨y, hy⟩⟩, ?_, ?_, ?_, ?_, fun a => (hP a).self_of_nhds⟩
  · rintro y ⟨a, ha⟩
    apply ContDiffAt.contDiffWithinAt
    apply contDiffAt_const.congr_of_eventuallyEq
    exact ha.mono fun z hz => congrArg (fun L : Submodule ℝ (Space m) => L.starProjection) hz
  · rintro y ⟨a, ha⟩
    rw [ha.self_of_nhds]
    exact hd a
  · intro a
    rw [(hP a).self_of_nhds]
    exact local_secants K hfin a (P₀ a) (hs a)
  · rintro y ⟨a, ha⟩
    exact ha.mono fun z hz _ => hz.trans ha.self_of_nhds.symm

end AffineLeafSmoothing
