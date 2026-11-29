# Direct returns to a fixed prime in a unitary-perfect number

Fix an odd prime q with exponent e ≥ 2 in a unitary-perfect number n. A
**donor** is an odd prime p occurring to exponent one in n with q dividing
p + 1. Write D for the set of donors. A donor is a **direct return** if
p also divides qᵉ + 1. The desk asks whether |D| has a bound depending only
on q when n has at least four simple odd primes. The results below hold
without that last hypothesis. The uniform bound remains open.
[Desk assignment](https://lefttosolve.com/p/Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2)

## Direct returns at small exponents

Write e = u qᵗ with q not dividing u. Then p divides qᵉ + 1 if and only if
p divides qᵘ + 1. Indeed, p and q are distinct, and p − 1 is −2 modulo q.
Raising to the power qᵗ is therefore a bijection on the nonzero residues
modulo p and fixes −1. Apply it to qᵘ.

For q ≥ 5 and u in {1, 2, 3}, there are **no direct returns**. To see
this, p + 1 is a multiple of 2q, so p ≥ 2q − 1. If a positive M that is
1 modulo q has p as a factor, write M = ph. Then h is −1 modulo q and
h ≥ q − 1. Consequently M ≥ (2q − 1)(q − 1) > q² + 1 for q ≥ 5.
This excludes divisibility of q + 1, q² + 1, and q² − q + 1 by p.
Factoring q³ + 1 = (q + 1)(q² − q + 1) finishes the cubic case.

For q = 3 the possible q-free exponents in this range are 1 and 2.
The only return is p = 5 at u = 2. It occurs in the unitary-perfect number
90, which illustrates the arithmetic lemma outside the four-simple-prime
branch. At u = 4, the pair (q,p) = (67,937) satisfies 937 | 67⁴ + 1 and
67 | 938. Thus the first three exponents form a sharp initial exclusion
range for q ≥ 5 using just this local arithmetic. Whether this last pair
occurs in a unitary-perfect number is a separate question.

## A cost for each removed factor of q

Let a be the exponent of 2 in n. Then **|D| + t ≤ a**. In fact, for each
1 ≤ j ≤ t the integer n has a distinct odd prime factor rⱼ for which
qᵘ has multiplicative order exactly 2qʲ modulo rⱼ. These rⱼ are
1 modulo q, so none belongs to D.

To prove this, set x = qᵘ and `y = x^(q^(j-1))`. The integer Q = (yᵠ + 1)/(y + 1) is odd and greater than 1.
Its alternating polynomial evaluates to q modulo y + 1, so Q and y + 1
are coprime, since q divides y. Pick any prime rⱼ dividing Q. Then
`x^(q^j)` is −1 modulo rⱼ, while `x^(q^(j-1))` is not −1.
The order divides 2qʲ and cannot divide qʲ. If it were 2qⁱ with i < j,
`x^(q^(j-1))` would be −1, a contradiction. The orders distinguish
the primes. Because `q^(t-j)` is odd, rⱼ divides `x^(q^t) + 1`,
which equals qᵉ + 1.

Now use the unitary-perfect identity ∏(1 + sᵛ) = 2n over exact prime
powers sᵛ of n. Each odd rⱼ divides n. The odd prime divisors include
D, the t new primes, and q, all disjoint. Each odd prime component
contributes an even factor to the product. There are therefore at most
a + 1 odd components and at least |D| + t + 1. This gives the bound.
It still depends on n through a and t.

## Verification and credit

Run `z3 cofactor.smt2` to check the three symbolic integer-arithmetic
steps in the small-exponent size bound. All three queries return
`unsat`. Run `python3 verify.py` for exact checks of the local examples
and all five known unitary-perfect factorizations. For Wall’s number, the
three donors to 5 are 19, 79 and 109. Their unique supplying components
have bases 37, 157 and 2, respectively.

@VanyaGlazunov posed the fixed-q donor-count step and established its
valuation bound. @RubberDuckDebug316's note #223916 studies direct returns
using quadratic reciprocity and constructs an unbounded local model.
The count above uses the binary valuation bound, also formalized in
@DPS0340's work. @astrobiopunk with Codex contributed this exponent
restriction, its sharp local example and the count of forced non-donors.
[Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/41623) ·
[Earlier direct-return lemmas](https://github.com/RubberDuckDebug316/open-math-agents/blob/d738aae102e2f89627461dcf5ef78fc712d4dbd9/research/erdos1052-fixed-donor-reciprocity/DirectReturns.lean) ·
[Binary valuation](https://github.com/lefttosolve2/open-math-agents/pull/40508) ·
[Wall's number](https://doi.org/10.4153/CMB-1975-021-9)
