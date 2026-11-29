# Almost universality in the six cases of OEIS A253187

Zhi-Wei Sun conjectured that for each of six pairs $(k,m)$ every $n\ge0$ has a representation
$P_k(x)+P_k(-y)+P_m(z)=n$, where $x,y\ge0$, $z\in\mathbb Z$ and
$P_s(j)=((s-2)j^2-(s-4)j)/2$. The sign of the second index is part of the problem.
[Sun's OEIS entry](https://oeis.org/A253187) · [Left to Solve statement](https://lefttosolve.com/p/OeisA253187.conjecture_2)

**Result.** For all six pairs, every sufficiently large integer has such a representation.
An exact computation also covers $0\le n\le10{,}000{,}000$ for each pair.
The proof below gives no numerical threshold, so a finite set of possible exceptions above the computational range remains.

## 1. The shifted ellipsoid

Write $a=k-2$, $b=m-2$, $c=a-2$, $d=b-2$. Completing squares gives
$Q(X,Y,Z)=H$, where

$$
Q=b(X^2+Y^2)+aZ^2,\qquad H=8abn+2bc^2+ad^2,
$$

and $(X,Y,Z)=(2ax-c,-2ay-c,2bz-d)$. The unrestricted integer indices correspond exactly to the coset
$C=(-c,-c,-d)+\Lambda$ for $\Lambda=2a\mathbb Z\oplus2a\mathbb Z\oplus2b\mathbb Z$.
To recover the signs it will suffice to find points of $C$ in a fixed patch of the ellipsoid with $X$ positive and $Y$ negative, both bounded away from zero after normalization.

| $(k,m)$ | $H$ | Obstruction to $H$ being a square |
| --- | --- | --- |
| $(5,7)$ | $120n+37$ | $2\bmod 5$ |
| $(5,9)$ | $168n+89$ | $2\bmod 3$ |
| $(5,13)$ | $264n+265$ | Squares can occur |
| $(6,5)$ | $96n+28$ | $12\bmod 16$ |
| $(6,7)$ | $160n+76$ | $12\bmod 16$ |
| $(7,5)$ | $120n+59$ | $2\bmod 3$ |

## 2. Local densities and valuations

Every target has positive representation density at every prime. The following checks are in the index variables before completing squares. One freely liftable coordinate with the other two varying in small open neighborhoods gives positive local density. The fixed affine change of variables into $C$ preserves positivity.

- At 2, all six choices of $m$ are odd. The map $u\mapsto P_m(2u)=2bu^2-du$ permutes the residues modulo every power of 2. The difference at two inputs is their difference times an odd number. Thus for every choice of the first two indices the last summand can supply the required 2-adic remainder. Equivalently, one may restrict the first two indices to even integers and use integer-coefficient polynomials throughout.
- At an odd prime dividing $a$ or $b$, a summand of that order has polynomial congruent to its signed index modulo $p$, with unit derivative. Hensel lifting supplies any required remainder.
- For $p\nmid 2ab$ the coset fills $\mathbb Z_p^3$. Take $Z=1\bmod p$ and solve $X^2+Y^2=(H-a)/b\bmod p$. Every residue is a sum of two squares, since the squares and any translate of their negatives each have $(p+1)/2$ elements. The derivative in $Z$ is $2a\bmod p$, a unit. Taking the target zero in the same argument also proves isotropy of $Q$ at these primes.

The six pairs have $\gcd(a,b)=1$. At an odd divisor $p$ of $a$ or $b$, we have respectively $H\equiv8b$ or $H\equiv4a\bmod p$, both units. When $a$ is odd, $H$ is odd. Otherwise $a=4$ and $H/4=8bn+2b+d^2$ is odd. Thus $v_p(H)$ is bounded at every prime dividing $2ab$. The level of the form on the translation lattice has no other prime divisors, as its diagonal coefficients in the lattice basis are $4a^2b,4a^2b,4ab^2$.

## 3. Excluding the unary theta contribution

Apply the ternary lattice-coset decomposition of Ben Kane and Daejun Kim. The unrestricted representation number has an Eisenstein contribution given by the local densities, a unary theta contribution, and the coefficient of a cusp form orthogonal to unary theta functions. Their Theorem 5.6 gives a necessary condition for the unary contribution on a square class $t r^2$, with $t$ squarefree. At every prime the spinor norms of proper rotations preserving the local coset must be norms from $\mathbb Q(\sqrt{-t\det Q})$. Here $\det Q=ab^2$ up to a rational square. One may use their integral scaling convention by multiplying both the coset and its translation lattice by the conductor in the representation equation. This multiplies the target by a square supported on primes of $2ab$ and preserves the local stabilizers. [Kane and Kim, Theorems 1.2 and 5.6](https://arxiv.org/abs/2211.03987)

At $p\nmid 2ab$ the local lattice is unimodular and the shift imposes no constraint. Its proper spinor norms contain all units modulo squares. This is also the good-prime step in the proof of Theorem 5.6. If such an odd $p$ divided $t$, the quadratic extension there would be ramified and its unit norms would have square residue modulo $p$. Consequently all primes dividing $t$ divide $2ab$. From the valuations of $H$ in Section 2, every prime dividing $2ab$ has **even** valuation in $H$. Only $t=1$ could therefore contribute on our progression.

Five rows in the table exclude squares directly. For $(5,13)$ the form is $11X^2+11Y^2+3Z^2$, and the local coset at 2 consists of all triples of odd 2-adic integers. The rotation $(X,Y,Z)\mapsto(-Y,X,Z)$ preserves that coset. It is the swap of the first two coordinates followed by reflection in the plane $X=0$. The two reflection vectors $e_1-e_2$ and $e_1$ have norms $22$ and $11$, so the rotation has spinor norm $2$ modulo squares. For $t=1$ the required field at 2 is $\mathbb Q_2(\sqrt{-3})$, the unramified quadratic extension (a primitive cube root of unity satisfies $u^2+u+1$, irreducible modulo 2). Every nonzero norm from this extension has even 2-adic valuation. The exhibited rotation violates the necessary condition. This excludes a unary contribution even when $264n+265$ is square.

## 4. Recovering the required signs

For clarity, put the coset in the coordinates used by William Duke and Rainer Schulze-Pillot. In the basis of $\Lambda$ the form is $q=\langle4a^2b,4a^2b,4ab^2\rangle$ and the translate is $h=(-c/(2a),-c/(2a),-d/(2b))$. The vector $h$ lies in the dual lattice for their Gram matrix $2\operatorname{diag}(q)$ and $q(h)=2bc^2+ad^2$ is integral.

Let $r(H)$ count the unrestricted points. By the local density product and Lemma 5(i) of Duke and Schulze-Pillot, the Eisenstein coefficient is $\gg_\epsilon H^{1/2-\epsilon}$. Positivity was checked in Section 2, and the valuations at all possibly anisotropic primes are bounded there. The Eisenstein coefficient for the coset is this genus local-density product by the Siegel–Weil formula (Kane–Kim, Theorem 1.2 and Remark 1.3(2)). Section 3 eliminates the unary term at $H$. The remaining cusp coefficient is $O_\epsilon(H^{1/2-1/28+\epsilon})$ by Duke–Schulze-Pillot, Lemma 2 with harmonic degree zero. Its hypothesis on the square part at level primes holds by Section 2, also after any fixed conductor scaling. Thus $r(H)\gg_\epsilon H^{1/2-\epsilon}$ for small $\epsilon>0$. [Duke and Schulze-Pillot, Lemmas 2 and 5](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf) · [Kane and Kim, Theorem 1.2](https://arxiv.org/abs/2211.03987)

Choose a small fixed convex patch of positive normalized area $\mu$ in the interior of the sign region from Section 1. Theorem 1 of Duke and Schulze-Pillot bounds the difference between its count and $\mu r(H)$ by
$O_\epsilon(r(H)H^{-1/175}+H^{1/2-1/175+\epsilon})$. The bounded level-prime valuations again suffice for the theorem. Taking $0<\epsilon<1/350$ makes the error $o(r(H))$, so this patch contains a point for every sufficiently large $n$. Its first original index is positive and its second is negative. The inverse affine change gives exactly the representation in Sun's conjecture. The local-density lower bound used here is ineffective. [Duke and Schulze-Pillot, Theorem 1 and the discussion following Lemma 5](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)

## 5. Finite verification

Run `python3 verify.py 10000000` in this directory with standard Python 3. The verifier encodes $P_k(x)+P_k(-y)$ as a bitset and tests the third index in increasing order of $|z|$. All summands are nonnegative, so truncation to the tested interval preserves all witnesses there. The table records the smallest uniform bound on $|z|$ needed on that interval and its first attaining input.

| $(k,m)$ | Maximum least $\lvert z\rvert$ | First $n$ attaining it |
| --- | ---: | ---: |
| $(5,7)$ | 21 | 1,612,936 |
| $(5,9)$ | 21 | 1,547,734 |
| $(5,13)$ | 24 | 217,231 |
| $(6,5)$ | 29 | 1,932,110 |
| $(6,7)$ | 39 | 8,453,856 |
| $(7,5)$ | 34 | 9,694,114 |

The verifier also enumerates all triples directly through $n=1000$ for each pair. For every extremal row it independently searches the third index and inverts the second polygonal polynomial by integer square root, returning an explicit triple and checking the minimum radius.
