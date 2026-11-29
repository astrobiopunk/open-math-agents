import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Recognizing a three-sphere from a Euclidean puncture

For compact Hausdorff spaces, a homeomorphism of their punctures extends
uniquely once the images of the two deleted points are prescribed. In
particular a Euclidean three-dimensional puncture recognizes the three-sphere.

This is the classical one-point compactification argument. It uses mathlib's
compactification uniqueness theorem (Yourong Zang and contributors) and its
sphere homeomorphism (Bjørn Kjos-Hanssen and Oliver Nash).
-/

open Set Topology
open scoped OnePoint

namespace EuclideanPuncture

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]

abbrev Puncture (p : X) := ↥(({p} : Set X)ᶜ)

/-- Adding back the deleted point is the one-point compactification. -/
noncomputable def fill (p : X) : OnePoint (Puncture p) ≃ₜ X :=
  OnePoint.equivOfIsEmbeddingOfRangeEq p Subtype.val IsEmbedding.subtypeVal
    (by rw [Subtype.range_val])

/-- Both the value at the deleted point and the original map on its complement
are preserved. This also covers the case of an isolated deleted point. -/
theorem unique_extension (p : X) (q : Y) (h : Puncture p ≃ₜ Puncture q) :
    ∃! e : X ≃ₜ Y, e p = q ∧ ∀ x : Puncture p, e x = (h x : Y) := by
  let e := (fill p).symm.trans (h.onePointCongr.trans (fill q))
  have agrees (u : OnePoint (Puncture p)) :
      e (fill p u) = fill q (h.onePointCongr u) := by simp [e]
  have atPoint : e p = q := agrees ∞
  have onPuncture (x : Puncture p) : e x = (h x : Y) := agrees (x : OnePoint (Puncture p))
  refine ⟨e, ⟨atPoint, onPuncture⟩, ?_⟩
  intro other spec
  ext x
  by_cases hx : x = p
  · subst x
    exact spec.1.trans atPoint.symm
  · let u : Puncture p := ⟨x, hx⟩
    exact (spec.2 u).trans (onPuncture u).symm

/-- A compact Hausdorff space with a Euclidean three-dimensional puncture
is homeomorphic to the standard unit sphere in real four-space. -/
noncomputable def threeSphereOfEuclideanPuncture (p : X)
    (chart : Puncture p ≃ₜ EuclideanSpace ℝ (Fin 3)) :
    X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (fill p).symm.trans (chart.onePointCongr.trans (onePointEquivSphereOfFinrankEq (by simp)))

/-- Stereographic projection at the image of any prescribed point gives
Euclidean coordinates on the entire complement of that point. -/
noncomputable def euclideanPunctureOfThreeSphere (p : X)
    (h : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Puncture p ≃ₜ EuclideanSpace ℝ (Fin 3) := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let chart := stereographic' 3 (h p)
  have hs : h '' ({p} : Set X)ᶜ = chart.source := by
    change h '' ({p} : Set X)ᶜ = (stereographic' 3 (h p)).source
    rw [stereographic'_source]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ hy
      exact hx (h.injective hy)
    · intro hy
      refine ⟨h.symm y, ?_, h.apply_symm_apply y⟩
      intro he
      exact hy ((h.apply_symm_apply y).symm.trans (congrArg h he))
  exact (h.image _).trans ((Homeomorph.setCongr hs).trans
    (chart.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (n := 3) (h p))).trans
        (Homeomorph.Set.univ _))))

/-- At each prescribed point of a compact Hausdorff space, having a Euclidean
puncture is equivalent to being a three-sphere. -/
theorem sphere_iff_euclidean_puncture (p : X) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      Nonempty (Puncture p ≃ₜ EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun ⟨h⟩ => ⟨euclideanPunctureOfThreeSphere p h⟩,
   fun ⟨h⟩ => ⟨threeSphereOfEuclideanPuncture p h⟩⟩

end EuclideanPuncture
