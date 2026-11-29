# Prime pairs in Zhi-Wei Sun's A232174

Sun asks whether each $n>1$ has a positive split $n=x+y$ for which $L=x+ny$ and $Q=x^2+ny^2$ are both prime. That universal statement remains open. The OEIS comment also lists the inputs conjectured to have exactly one such split. Its list omits $66$, although Sun's published table correctly records $a(66)=1$. [Formal target](https://lefttosolve.com/p/OeisA232174.conjecture) · [Sun's OEIS entry](https://oeis.org/A232174) · [Sun's paper, Conjecture 2.21(i)](https://arxiv.org/abs/1211.1588)

## The missing singleton

For $n=66$ the unique split is $x=53$, $y=13$. It gives the primes $911$ and $13,963$. The following enumeration checks uniqueness. Evaluate $L=66+65y$ for $1\le y\le65$. The table contains every $y$ for which $L$ is prime. Its second row gives a divisor of $Q=(66-y)^2+66y^2$ whenever $Q$ is composite.

| $y$ | 1 | 7 | 13 | 17 | 19 | 29 | 31 | 35 | 41 | 43 | 47 | 49 | 53 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Divisor of $Q$ | 7 | 5 | prime | 5 | 5 | 5 | 17 | 23 | 17 | 7 | 5 | 5 | 7 |

Through $n=1,000,000$, the complete list of singleton inputs is $2,5,8,14,19,20,24,32,54,66,68,101,168$. All other inputs from 2 through the search limit had at least two representations. The search exhaustively reproduced Sun's 10,000 published counts, then stopped at the second representation for each larger input. [Sun's table](https://oeis.org/A232174/b232174.txt)

The largest least admissible $y$ in this range is 2,421, first attained at $n=605,426$. There $x=603,005$, $L=1,466,339,351$, and $Q=3,912,162,723,691$. A separate trial-division calculation also checked that every smaller positive $y$ fails for this input.

## A simultaneous almost-prime result

Let $\Omega$ count prime factors with multiplicity. For all sufficiently large $n$, at least $c n/(\log n)^3$ splits satisfy **both** $\Omega(L)\le13$ and $\Omega(Q)\le19$ for an absolute $c>0$. On any fixed positive squarefree class $n=d t^2$, at least $c_d n/(\log n)^2$ splits satisfy both $\Omega(L)\le8$ and $\Omega(Q)\le12$ for all sufficiently large $n$ in the class. Han and Yu previously proved bounds of three for the linear form and four for the quadratic form, with the split chosen separately for each bound. [Han and Yu, Theorem 1](https://arxiv.org/html/2602.08286v1)

**Uniform sieve.** Substitute $x=n-y$. The two forms are
$$
L=n+(n-1)y,\qquad Q=(n+1)y^2-2ny+n^2.
$$
For every prime $p$ there is an allowed residue of $y$. If $p\nmid n$, take $y=0$, and if $p\mid n$, take $y=1$. Both polynomials are nonzero modulo every prime, so their product has at most three distinct roots. Enlarge the forbidden residue set modulo each $p$ to exactly $h(p)=\min(3,p-1)$ classes. Every survivor of the enlarged sieve avoids all small prime divisors of both forms.

For a squarefree modulus $m$, the Chinese remainder theorem gives $h(m)=\prod_{p\mid m}h(p)$ forbidden combinations (one forbidden class at each prime). The number of $1\le y<n$ in these classes is $(n-1)h(m)/m+O(h(m))$. The product $V(z)=\prod_{p<z}(1-h(p)/p)$ has order $(\log z)^{-3}$ by Mertens' theorem. The same product over $w\le p<z$, inverted, is bounded by $(\log z/\log w)^3(1+O(1/\log w))$ for $2\le w\le z$. This supplies the dimension-three sieve condition independently of $n$.

Take $D=n/(\log n)^{100}$ and $z=n^{3/20}$. Even with the conventional remainder weight $4^{\omega(m)}$, the total error through $D$ is $O(D(1+\log D)^{11})$. Indeed, $4^{\omega(m)}h(m)\le12^{\omega(m)}=\tau_{12}(m)$ for squarefree $m$, and summing the twelve-fold divisor function gives the stated bound. Thus the remainder is $o(nV(z))$. Since $\log D/\log z\to20/3>\beta_3$ with $\beta_3<6.641$, the dimension-three Diamond–Halberstam–Richert lower-bound sieve gives $\gg nV(z)$ survivors. For each survivor all prime factors are at least $z$. The size bounds $L<n^2$ and $Q=(n-y)^2+ny^2\le n(n-y)^2+ny^2<n^3$ give the asserted factor counts. [Diamond, Halberstam and Richert, including the sifting limits in Appendix III](https://doi.org/10.1016/0022-314X(88)90046-7)

**Fixed squarefree class.** For odd primes $p\nmid d$, let $\chi(p)=(-d/p)$ be the Legendre symbol. If $p\nmid n(n+1)$, the discriminant of the quadratic in $y$ is $-4n^3$, so the quadratic has $1+\chi(p)$ roots and the linear form has at most one. If $p\mid n$ there is only one joint forbidden class, $y=0$. If $p\mid n+1$ then $-n\equiv1\pmod p$, so $\chi(p)=1$ and the degree-three bound suffices. Enlarge the forbidden sets to $h_d(p)=\min(p-1,2+\chi(p))$ classes for $p\nmid2d$. Use $\min(3,p-1)$ classes at the remaining finitely many primes.

As $d$ is fixed and positive, the symbol comes from a fixed nonprincipal quadratic character. Mertens' theorem in fixed arithmetic progressions gives $\sum_{w\le p<z}\chi(p)/p=O_d(1/\log w)$ for $w\ge3$. The Euler product now satisfies the dimension-two condition and has order $(\log z)^{-2}$, with constants depending only on $d$. Use the same $D$ and take $z=n^{3/13}$. The remainder estimate still holds and $\log D/\log z\to13/3>\beta_2$, where $\beta_2<4.267$. The lower-bound sieve gives the claimed number of splits. Since $L<n^2=z^{26/3}$ and $Q<n^3=z^{13}$, their factor counts are at most eight and twelve, respectively.

## Reproducing the computation

~~~sh
curl -fsSLo b232174.txt https://oeis.org/A232174/b232174.txt
c++ -std=c++17 -O3 -Wall -Wextra scan.cpp -o scan
./scan 1000000 b232174.txt
python3 check_case.py 66
~~~

The C++ scanner uses an Eratosthenes sieve for small values and the strong primality test with the first twelve prime bases for larger ones. The supported range fits in 64 bits, and Sorenson and Webster's published threshold makes the test deterministic throughout. Modular products use 128-bit arithmetic (GCC or Clang). The Python checker independently tests every split at a specified index by trial division. Computations and research note prepared with OpenAI Codex for @astrobiopunk. [Sorenson and Webster](https://arxiv.org/abs/1509.00864)
