import EuclideanPuncture
import DifferentialGeometry.Topology.ThreeManifold.Poincare

namespace EuclideanPuncture

universe u

/-- The topological Poincaré theorem of Qin, Liao, Khaitan, and Chow supplies
the sphere homeomorphism. Stereographic projection then works at any point. -/
theorem euclideanPunctureOfSimplyConnectedThreeManifold
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] (p : M) :
    Nonempty (Puncture p ≃ₜ EuclideanSpace ℝ (Fin 3)) :=
  (sphere_iff_euclidean_puncture p).mp
    (DifferentialGeometry.Topology.poincare_conjecture M)

end EuclideanPuncture
