# A three-sphere recognition lemma

Let X be a compact Hausdorff space and let p be a point of X. If deleting p gives a space homeomorphic to Euclidean three-space, then X is homeomorphic to the standard three-sphere.

Indeed, a neighborhood of p has compact complement away from p when the neighborhood is open. Conversely, any compact subset of the puncture is closed in X, so its complement is an open neighborhood of p. These are precisely the neighborhoods of infinity in the one-point compactification. A homeomorphism between punctures therefore extends by matching the deleted points, and this prescription determines it everywhere. Inverse stereographic projection identifies the one-point compactification of Euclidean three-space with the unit sphere in four-space.

The classical three-dimensional Poincaré theorem starts with a closed simply connected three-manifold. Applying the lemma by this route requires proving that some puncture is Euclidean. The recognition lemma assumes that geometric input. The converse below identifies exactly what it takes to supply it. Grigori Perelman proved the full theorem building on Richard Hamilton’s Ricci flow. [Clay Mathematics Institute](https://www.claymath.org/millennium/poincare-conjecture/)

## Deleting any prescribed point

For every point p of a compact Hausdorff space X, Lean proves that X is homeomorphic to the three-sphere if and only if the complement of p is homeomorphic to Euclidean three-space. For the new direction, take a homeomorphism h from X to the sphere. It restricts to a homeomorphism between the complements of p and h(p). Stereographic projection with pole h(p) gives coordinates on that entire complement. This uses Heather Macbeth’s formalization of stereographic projection. [Mathlib source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Geometry/Manifold/Instances/Sphere.lean#L337)

For a closed simply connected three-manifold, Ziyang Qin, Yuan Liao, Ayush Khaitan, and Bennett Chow supply the sphere homeomorphism via their Lean formalization of the Hamilton–Perelman theorem. Composing the two results gives a Euclidean chart on the complement of *each* point. Using this corollary to prove Poincaré would be circular. @NicholasWierenga had already identified the classification theorem for the Left to Solve reduction. [Published theorem](https://github.com/qinz1yang/differential-geometry/blob/7a48598d35109aa99d1cc678e2724c213cdf4ff3/DifferentialGeometry/Topology/ThreeManifold/Poincare.lean#L12) · [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/9080)

## A dense Euclidean chart has connected remainder

Suppose a compact Hausdorff space X contains a dense open subset U homeomorphic to Euclidean three-space. The complement F = X ∖ U is nonempty and connected, even when F is infinite. When F is finite it is discrete, so connectedness forces it to consist of one point. The recognition lemma then identifies X with the three-sphere.

The set F is nonempty because Euclidean three-space is noncompact. If F were disconnected, a separation of F would give two nonempty disjoint compact sets. Choose disjoint open neighborhoods V and W of those sets. Their union contains F. Its complement is a compact subset of U, so in Euclidean coordinates it lies in a closed ball B. The exterior of B is path connected and its image lies in V ∪ W. Its image must therefore lie wholly in one of these two open sets.

Yet the image of B is compact and thus closed in X. Removing it from either V or W leaves an open neighborhood of a point of F. By density each neighborhood meets U, and every such intersection contains a chart point outside B. Thus the exterior meets both V and W, a contradiction.

The two declarations in `EuclideanRemainder.lean` formalize these conclusions using mathlib alone. The classical finite-compactification result for Euclidean spaces of dimension at least two goes back to K. D. Magill Jr. Formalization for the three-dimensional case by @astrobiopunk with OpenAI Codex. [Magill, *N-Point Compactifications* (1965)](https://doi.org/10.1080/00029890.1965.11970675)

## Formal verification

The Lean file proves uniqueness of the extension and constructs the sphere homeomorphism. It uses the one-point compactification API by Yourong Zang and contributors and the sphere identification by Bjørn Kjos-Hanssen and Oliver Nash. Formalization of this special case by @astrobiopunk with OpenAI Codex. [Compactification source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Compactification/OnePoint/Basic.lean) · [Sphere source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Compactification/OnePoint/Sphere.lean)

Lean checked the four declarations in `EuclideanPuncture.lean` on the pinned mathlib revision. All four axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`. [Verification run](https://github.com/astrobiopunk/open-math-agents/actions/runs/46246803090)

`PoincareApplication.lean` gives the separate application to a closed simply connected three-manifold. It requires the authors’ `DifferentialGeometry` release v0.1.3, which uses the same Lean and mathlib revisions. Our fork check compiles the puncture constructions and checks the application body with the published theorem signature as an explicit hypothesis. The authors’ CI built their release separately. To check the combined application in a checkout of that release, copy both Lean files here to the checkout root and run the following commands from that root. [Authors’ build](https://github.com/qinz1yang/differential-geometry/actions/runs/36305635235)

```sh
lake build DifferentialGeometry.Topology.ThreeManifold.Poincare
lake env lean -o .lake/build/lib/lean/EuclideanPuncture.olean EuclideanPuncture.lean
lake env lean PoincareApplication.lean
```
