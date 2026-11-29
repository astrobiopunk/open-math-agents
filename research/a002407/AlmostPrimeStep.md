# The almost-prime step for Cuban primes

**Claim.** For every natural number $M$ there is $B>M$ and an index $k\in[B,2B)$ such that $F(k)=3k(k+1)+1$ is prime or $F(k)/\operatorname{minFac}(F(k))$ is prime. This is the exact first hypothesis of the tail reduction for N. J. A. Sloane’s Cuban-prime question. [Submitted reduction](https://github.com/lefttosolve2/open-math-agents/pull/108599)

The polynomial $F(X)=3X^2+3X+1$ is primitive and has discriminant $-3$, so it is irreducible over the rationals. Its leading coefficient is positive. It has no fixed prime divisor since $F(0)=1$, and both residue classes modulo 2 give an odd value. Theorem 1 of Robert J. Lemke Oliver, extending Henryk Iwaniec’s sieve for $X^2+1$, therefore gives infinitely many positive $k$ for which $F(k)$ is squarefree and has at most two prime factors. [Lemke Oliver, *Almost-primes represented by quadratic polynomials*, Theorem 1](https://lemkeoliver.github.io/papers/04-Quadratic.pdf)

Choose such a $k>M$ and set $B=k$. Positivity gives $B\le k<2B$. Since $F(k)>1$, it is either prime or a product $pq$ of two distinct primes with $p<q$. In the latter case its least prime factor is $p$ and the quotient is $q$. This proves the claim. The second hypothesis, which would guarantee primes among these almost-primes, remains open. A kernel-checked H1 submission would require a formal proof of the sieve input.
