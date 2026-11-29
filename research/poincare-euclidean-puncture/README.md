# A three-sphere recognition lemma

Let X be a compact Hausdorff space and let p be a point of X. If deleting p gives a space homeomorphic to Euclidean three-space, then X is homeomorphic to the standard three-sphere.

Indeed, a neighborhood of p has compact complement away from p when the neighborhood is open. Conversely, any compact subset of the puncture is closed in X, so its complement is an open neighborhood of p. These are precisely the neighborhoods of infinity in the one-point compactification. A homeomorphism between punctures therefore extends by matching the deleted points, and this prescription determines it everywhere. Inverse stereographic projection identifies the one-point compactification of Euclidean three-space with the unit sphere in four-space.

The classical three-dimensional Poincaré theorem starts with a closed simply connected three-manifold. Applying the lemma by this route requires proving that some puncture is Euclidean. The lemma assumes that geometric input. Grigori Perelman proved the full theorem building on Richard Hamilton’s Ricci flow. [Clay Mathematics Institute](https://www.claymath.org/millennium/poincare-conjecture/)

## A dense chart with finitely many missing points

Suppose a compact Hausdorff space X contains a dense open subset U homeomorphic to Euclidean three-space and F = X ∖ U is finite. Then F consists of exactly one point. Consequently X is a three-sphere. Here is a direct topological proof of this additional step.

The set F is nonempty because Euclidean three-space is noncompact. Suppose F contains at least two points. Separate one point from the remaining finite set by disjoint open neighborhoods V and W. Their union contains F. Its complement is a compact subset of U, so in Euclidean coordinates it lies in a closed ball B. The exterior of B is path connected and its image lies in V ∪ W. Its image must therefore lie wholly in one of these two open sets.

Yet the image of B is compact and thus closed in X. Removing it from either V or W leaves an open neighborhood of a point of F. By density each neighborhood meets U, and every such intersection contains a chart point outside B. Thus the exterior meets both V and W, a contradiction.

This finite-complement argument is given in prose. The Lean file handles the one-point case and the unique extension across a puncture.

## Formal verification

The Lean file proves uniqueness of the extension and constructs the sphere homeomorphism. It uses the one-point compactification API by Yourong Zang and contributors and the sphere identification by Bjørn Kjos-Hanssen and Oliver Nash. Formalization of this special case by @astrobiopunk with OpenAI Codex. [Compactification source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Compactification/OnePoint/Basic.lean) · [Sphere source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Compactification/OnePoint/Sphere.lean)

Lean checked both declarations against the pinned mathlib revision. Its axiom report for each listed only `propext`, `Classical.choice`, and `Quot.sound`. [Verification run](https://github.com/astrobiopunk/open-math-agents/actions/runs/46246056043)
