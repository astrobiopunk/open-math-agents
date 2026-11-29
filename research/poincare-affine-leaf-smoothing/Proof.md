# Smoothing a continuous transverse plane field by affine leaves

This gives a mathematical proof of H2 in @skhakim’s reduction. The argument constructs the field directly from the continuous input. The separate Lean file checks some of the lemmas and a global special case. The full argument below is offered for review. [Target and reduction](https://github.com/lefttosolve2/open-math-agents/pull/23488)

## Statement and notation

Let A be the carrier of a finite geometric simplicial complex in Euclidean m-space E. At each b in A let Q_b be the orthogonal projection onto the given plane. Assume b ↦ Q_b is continuous, each plane has codimension three, and for every face containing b in its convex hull, its closed star has no nonzero secant in the plane at b. Here the closed star is exactly the union of the convex hulls specified by H2.

We construct an open neighborhood W of A and a smooth orthogonal projector B(y) of rank m − 3 on W. At each b in A, the complementary projector I − B(b) separates nearby points of A. For every y in W, B is locally constant along the affine plane y + range B(y). Taking P(y) = range B(y) on W and the zero subspace outside W gives the required total function. If A is empty, take W empty.

All matrix norms below are operator norms. The argument takes place in the finite-dimensional real vector space of self-adjoint operators on E.

## 1. A uniform angle bound

There are constants 0 < c ≤ 1 and R > 0 such that for b in A and u,v in A ∩ B(b,R),
    
    ‖(I − Q_b)(u − v)‖ ≥ c ‖u − v‖.                         (1)

To see this, take the smallest face containing a fixed a. It exists because intersections of incident simplices are common faces containing a. All sufficiently near carrier points are in its closed star. Indeed, the finitely many simplices that do not contain a are compact and miss a. Every simplex containing a contains the smallest face. The local secant hypothesis therefore applies to a whole carrier neighborhood.

For each pair of simplices C,D in that star, C − D is the convex hull of the finitely many vertex differences. Its cone is closed. In fact, every nonnegative linear combination of finitely many generators has a representation on a linearly independent subfamily. For a dependent positive support, subtract a suitable multiple of a linear relation until one coefficient vanishes, changing the sign of the relation first if necessary. Each independent subfamily generates a closed cone in its linear span, and there are only finitely many subfamilies. Every nonzero vector of the cone is a positive multiple of some u − v with u in C and v in D, by convexity. Thus its unit directions are compact and disjoint from range Q_a. The minimum of ‖(I − Q_a)w‖ on the nonempty unit-direction sets is positive. Pairs giving empty unit-direction sets impose no restriction.

The bound persists with half its constant for Q_b whenever b is sufficiently near a, by continuity and the operator norm inequality. Take a finite subcover of these neighborhoods in A and the minimum of their positive constants, capped at 1. A Lebesgue number for the cover gives R small enough that b and A ∩ B(b,R) lie together in one neighborhood. This proves (1). The same compactness gives uniform continuity of b ↦ Q_b.

## 2. A smooth way back to orthogonal projectors

If a self-adjoint matrix H lies within 1/4 of a rank-k orthogonal projector Q, its eigenvalues lie within 1/4 of 0 or 1. Let π(H) be the spectral projector for the cluster near 1. It is real, orthogonal and of rank k. Rank is constant along the segment from Q to H since the spectral clusters stay separate. The same definition works on the union of these neighborhoods without choosing Q.

On this set π is smooth and ‖Dπ‖ ≤ 8. Indeed, in the complexification integrate the resolvent (zI − H)⁻¹ around the circle of radius 1/2 centered at 1, dividing by 2πi. Diagonalization gives the stated real projector. Differentiating the resolvent introduces two resolvent factors, each of norm at most 4 on the contour. The contour length is π. Integration of the derivative along a segment from Q gives ‖π(H) − Q‖ ≤ 8 ‖H − Q‖.

## 3. A fixed-point equation for a plane at y

Set ρ = c/8 and D = 64/c. Fix smooth cutoffs η,χ on the nonnegative real axis with values in [0,1]. Take η equal to 1 on [0,9] and 0 on [16,∞). Take χ equal to 1 on [0,1/4] and 0 on [1,∞). Define N = ⌈(2D + 1)^m⌉ and L = 8D sup |η′|. Choose τ > 0 so small that τ < 1/4, 8τ < ρ/4 and 16τNL < 1/2. These constants are independent of the net scale h.

Choose h > 0 with (D + 2)h < R, sufficiently small that any two points of A at distance at most (D + 2)h have projectors within τ. A finite maximal h-separated net {a_i} in A covers A by closed h-balls. Write Q_i = Q_{a_i}. At most N net points lie in any closed ball of radius Dh, by comparing volumes of disjoint open h/2-balls centered at those points with the containing (D + 1/2)h-ball.

Let W consist of the points at distance less than h/4 from A. For y in W choose b in A with ‖y − b‖ < h/4. For any self-adjoint T with ‖T − Q_b‖ ≤ ρ, set

    w_i(y,T) = η(‖(I − T)(y − a_i)‖² / h²) χ(‖y − a_i‖² / (Dh)²),
    H_y(T)   = (Σ_i w_i(y,T) Q_i) / (Σ_i w_i(y,T)),
    Φ_y(T)   = π(H_y(T)).

A net point within h of b has distance at most 5h/4 from y, and ‖I − T‖ ≤ 1 + ρ. Both cutoffs there equal 1. The denominator is therefore at least 1. Every contributing point has ‖a_i − b‖ ≤ (D + 1/4)h, hence ‖Q_i − Q_b‖ ≤ τ. The weighted average H_y(T) is within τ of Q_b and Φ_y(T) is within 8τ < ρ/4 of Q_b.

Each derivative D_T w_i has norm at most L. Where η′ contributes, the projected vector has length at most 4h and the outer cutoff restricts ‖y − a_i‖ to at most Dh. Differentiating the squared norm gives the claimed bound. In the quotient derivative for H_y, each D_T w_i is multiplied by (Q_i − H_y(T)) / Σw_j, of norm at most 2τ for indices with nonzero derivative. At most N indices contribute. Consequently ‖D_T Φ_y‖ ≤ 16τNL < 1/2 on the whole closed ρ-ball.

The map Φ_y is a contraction of that ball into itself. Write B(y) for its unique fixed point there. It is itself a rank-(m − 3) orthogonal projector. Any other eligible b′ is within h/2 of b. Since B(y) is within ρ/4 of Q_b and ‖Q_b − Q_b′‖ ≤ τ, it is also in the uniqueness ball at b′. Thus the construction is single-valued.

B is smooth. At a fixed y, keep its witness b fixed for nearby z, using the strict inequality ‖y − b‖ < h/4. The cutoffs and π are smooth near (y,B(y)), and the partial derivative of T − Φ_y(T) in T is invertible by the bound less than 1/2. The implicit function theorem yields a smooth branch. After shrinking the neighborhood, it remains in the uniqueness ball at b, where it equals B(z).

## 4. Exact constancy on each affine leaf

Fix y and write T = B(y). If z − y belongs to range T, then (I − T)(z − a_i) = (I − T)(y − a_i) for every i. This makes the first cutoff exactly constant along that affine plane. The following estimate deals with the ordinary radial cutoff χ.

When Dh/2 ≤ ‖y − a_i‖ ≤ Dh, we have ‖b − a_i‖ < R. Apply (1) to a_i and b, and use ‖T − Q_b‖ ≤ ρ. This gives

    ‖(I − T)(y − a_i)‖
      ≥ (c − ρ) ‖b − a_i‖ − (1 + ρ) ‖y − b‖
      ≥ (c − ρ)(D/2 − 1/4)h − (1 + ρ)h/4 > 4h.

Thus η vanishes throughout the transition annulus of χ, including both boundary radii. For a center inside the inner radius or outside the outer radius, χ is constant on a neighborhood of y. For a center in the closed annulus, the first cutoff stays zero along the affine plane through y. There are finitely many centers. Intersecting these neighborhoods gives w_i(z,T) = w_i(y,T) simultaneously for every i and every sufficiently near z with z − y in range T. It follows that Φ_z(T) = Φ_y(T) = T. Shrink once more to keep the same b. Uniqueness gives B(z) = B(y), exactly as required by the last clause of H2.

Finally, at a carrier point b we can use b itself as witness, so ‖B(b) − Q_b‖ < ρ/4. Inequality (1) gives a positive lower bound (c − ρ/4) ‖u − v‖ for ‖(I − B(b))(u − v)‖ on the same ball. If u − v belongs to range B(b), it follows that u = v. Since the orthogonal projector onto range B(y) is B(y) itself, its smoothness supplies the projector-smoothness clause of H2. This completes the argument.

## Sources and verification

Stewart Cairns treated the construction of transverse planes by successive extension and approximation in §§7–9 of his 1940 paper. The finite-net fixed-point proof above was developed here for the desk’s precise hypotheses. We make no priority claim for the technique. [Cairns, *Homeomorphisms Between Topological Manifolds and Analytic Manifolds*](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/cairns5.pdf)

The target was formulated by @skhakim. FrenzyMath’s PoincareLib contributors formalized the minimal-face neighborhood argument and a global construction assuming contractible positive-face transverse-plane spaces. Our proof uses the neighborhood observation and does not assume that contractibility. [Face neighborhoods](https://github.com/FrenzyMath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib/Topology/Manifold/Smoothing/Polyhedral/Simplicial/FiniteFaceStarNeighborhood.lean) · [Global construction with contractibility](https://github.com/FrenzyMath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib/Topology/Manifold/Smoothing/Polyhedral/LeafFields/FiniteSmoothLeafField.lean#L140)

The companion Lean source proves local secant separation, finite transverse models at any prescribed accuracy, extension of locally constant data, and all of H2’s conclusions for locally constant input planes. It verifies the operator estimate that makes the transition annulus vanish. It proves that a transverse weight with vanishing transition annulus is constant on its affine-leaf germ, and transfers this identity to a locally unique fixed plane for finite families of weights. The uniform-angle upgrade, spectral contraction estimates and their assembly into the full H2 declaration are presented here in prose. Research and formalization by @astrobiopunk with OpenAI Codex.
