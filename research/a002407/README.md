# How isolated can a Cuban prime be?

A002407 lists primes of the form $F(k)=(k+1)^3-k^3=3k(k+1)+1$ for positive integers $k$. Whether infinitely many such primes exist remains open. Here we give a deterministic certificate for a **4,167-digit prime** with **1,000 consecutive composite values of $F$ on each side**. We also show that infinitely many centres with at most two prime factors have composite neighbors out to a distance proportional to the logarithm of the index. All distances below are measured in indices $k$. [OEIS A002407](https://oeis.org/A002407) · [Formal target](https://lefttosolve.com/p/OeisA2407.conjecture)

## A certified example

The centre is $N=F(k)$ with $k=A\,2^{4626}$. The file [certificate.json](certificate.json) gives $A$ exactly in hexadecimal. [verify.py](verify.py) proves primality using one modular exponentiation, integer arithmetic and a square test. It then finds and checks a proper divisor of every $F(k+h)$ for $1\le |h|\le1000$. The 2,000 checks use 228 distinct prime divisors, the largest of which is 3,313.

**Why the primality test works.** Set $L=2^{4626}$. The checker verifies $L\mid N-1$, $1<N<L^3$ and $23^{(N-1)/2}\equiv-1\pmod N$. For each prime divisor $p$ of $N$, the order of 23 modulo $p$ divides $N-1$ but does not divide $(N-1)/2$. Thus $L\mid p-1$. A composite $N$ would split as $(1+Lu)(1+Lv)$ for positive integers $u,v$. Since $uv<L$, we have $2\le u+v\le uv+1\le L$. With $R=(N-1)/L$, the sum $S=u+v$ must be the unique representative of $R\bmod L$ in $[1,L]$, and $uv=(R-S)/L$. The resulting discriminant $S^2-4(R-S)/L$ must be a nonnegative square. The checker rules this out. This is the factored-$N-1$ method of Brillhart, Lehmer and Selfridge specialized to a power of two. [Brillhart, Lehmer and Selfridge](https://doi.org/10.1090/S0025-5718-1975-0384673-1)

**How the index was found.** Start with all 2,000 nonzero offsets uncovered. At each successive prime $p\equiv1\pmod3$, choose a residue for $k$ that keeps $F(k)$ nonzero and covers the largest number of remaining offsets with $p\mid F(k+h)$. Break ties using the least nonnegative residue. Skip primes that cover nothing. Combining the chosen residues gives $k\equiv r\pmod M$ by the Chinese remainder theorem. Take $A_0$ to be the least nonnegative residue of $2^{-4626}r\bmod M$. The multiplier in the certificate is $A=A_0+49M$. Probable-prime screening was used to find the candidate. The proof above verifies it independently.

## What can be proved for arbitrarily large indices

There are constants $c,\eta>0$ such that, for all sufficiently large $X$, at least $\eta X/\log X$ positive indices $k\le X$ satisfy both conditions below.

- $F(k)$ is prime or a product of two distinct primes.
- Every $F(k+h)$ with $1\le|h|\le c\log X$ is composite.

**The centres.** The polynomial has discriminant $-3$, positive leading coefficient and no fixed prime divisor since $F(0)=1$. Use the sifted lower bound in the Iwaniec–Lemke Oliver proof for irreducible quadratics. For some fixed $\gamma>0$, it supplies $\gg X/\log X$ indices $k\le X$ for which $F(k)$ is squarefree, has at most two prime factors, and has no prime factor below $X^\gamma$. For the last condition one needs the proof of the lower bound. In Lemke Oliver's Sections 2.1–2.3 the positive lower bound is obtained from weights at most one on squarefree values coprime to the product of primes below $z=X^\gamma$, and a positive weight forces at most two factors. Discard $k\le 2\sqrt X$, which costs $o(X/\log X)$. [Iwaniec (1978)](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0047/LOG_0016.pdf) · [Lemke Oliver (2012)](https://lemkeoliver.github.io/papers/04-Quadratic.pdf)

**Two indices at a time.** Fix $h\ne0$. A prime dividing $F(k)$ cannot divide $k$. Modulo that prime, $(k+1)/k$ is a nontrivial cube root of unity. Conversely each such root determines one residue of $k$. Thus only primes $p\equiv1\pmod3$ can divide $F$, and at each such prime exactly two residue classes do. For the product $F(k)F(k+h)$ the two translates exclude four classes unless they overlap. The identity $F(k+h)-F(k)=3h(2k+h+1)$ shows that an overlap requires $p\mid D(h)=h(3h^2+1)$. Indeed if $p\nmid h$, substituting $2k=-h-1$ gives $4F(k)=3h^2+1\pmod p$.

Choose sufficiently small fixed $0<\delta<\min(\gamma,1/4)$ and set $z=X^\delta$. The number of $k\le X$ for which neither value has a prime divisor below $z$ is
$$
\ll \frac{X}{(\log X)^2} B(h),\qquad
B(h)=\prod_{p\mid D(h),\ p\equiv1\ (3)}(1+5/p).
$$
Here are the uniformity details. For each squarefree modulus $d$, if $\nu_h(p)$ counts the excluded classes, the count in all their intersections is $X\nu_h(d)/d+O(\nu_h(d))$, where $\nu_h(d)\le4^{\omega(d)}$ is multiplicative. The dimension-four upper-bound sieve applies uniformly since $\nu_h(p)\le4$ and all nonzero densities start at $p=7$. Use level $X^{1/2}$ and choose $\delta$ small enough for a fixed upper-sieve constant. The divisor-weighted remainder is $O(X^{1/2}(\log X)^{O(1)})$, by summing a fixed divisor function. The main term is bounded by a constant times $X\prod_{p<z}(1-\nu_h(p)/p)$. Mertens' theorem in the two reduced classes modulo 3 gives $\prod_{p<z,\ p\equiv1\ (3)}(1-4/p)\asymp(\log z)^{-2}$. At an overlap at least two classes are still excluded, giving a correction at most $(p-2)/(p-4)\le1+5/p$ for $p\ge7$. This proves the estimate. [Combinatorial upper and lower sieves, Diamond, Halberstam and Richert](https://doi.org/10.1016/0022-314X(88)90046-7)

**Averaging the overlaps.** We have $\sum_{1\le h\le H}B(h)\ll H$ for $H\ge2$. Expand the product over squarefree $d\mid D(h)$, supported on primes $1\bmod3$, with coefficients $5^{\omega(d)}/d$. For $d\le H$ there are at most $3^{\omega(d)}(H/d+1)$ possible $h$, by the Chinese remainder theorem applied to the cubic $D$. These terms sum to $O(H)$ since $\sum_{d\ {\rm squarefree}}15^{\omega(d)}/d^2$ converges. For $d>H$ the entire contribution for a fixed $h$ is at most $H^{-1}6^{\omega(|D(h)|)}=H^{-1+o(1)}$ uniformly, by $|D(h)|\ll H^3$ and the elementary divisor bound. Negative shifts have the same product.

Taking $H=\lfloor c\log X\rfloor$, at most $O(cX/\log X)$ of the candidate centres have even one neighbor in this window with no prime divisor below $z$. Choose $c$ smaller than the lower-bound constant divided by the implied upper-bound constant. A positive proportion of the lower bound survives. For these indices each neighbor exceeds $z$ and has a prime factor below $z$, proving compositeness. The argument allows the centre to be a semiprime. It leaves open whether the prime centres are infinite.

## An exact scan through 100 million indices

| Quantity for $1\le k\le100,000,000$ | Result |
|---|---:|
| Prime values of $F(k)$ | 9,389,636 |
| Adjacent pairs of prime values | 695,148 |
| Consecutive triples of prime values | 29,835 |
| Largest difference between successive prime-producing indices | 152 |
| First endpoints of that gap | 96,382,845 and 96,382,997 |

Counts of pairs and triples include overlapping occurrences. There is exactly one run of four, at $k=1,2,3,4$. Indeed $F(k)$ is divisible by 7 at $k\equiv1,5\pmod7$, so every four successive indices hit a multiple of 7. On positive indices that multiple can equal 7 only at $k=1$.

The scanner finds all possible prime divisors up to $\lfloor\sqrt{F(100,000,000)}\rfloor$. For $p\equiv1\pmod3$, take a nontrivial cube root $\omega$ modulo $p$. The two index residues are $r=(\omega-1)^{-1}=-(\omega+2)/3$ and $-1-r$. Strike both progressions, retaining the exceptional term when $F(k)=p$ itself. All 10,000 terms in David A. Corneth's published table matched. The first 1,000 terms of that table are due to T. D. Noe. N. J. A. Sloane contributed the OEIS sequence and its infinitude comment, and documented A. J. C. Cunningham's historical use of the name. [OEIS credits](https://oeis.org/A002407/internal) · [Reference table](https://oeis.org/A002407/b002407.txt)

~~~sh
python3 verify.py
curl -fsSLo b002407.txt https://oeis.org/A002407/b002407.txt
c++ -std=c++17 -O3 -Wall -Wextra scan.cpp -o scan
./scan 100000000 b002407.txt
~~~

Research and computation prepared with OpenAI Codex for @astrobiopunk.

## A Lean proof for composite intervals

For any length and any starting bound, some interval of that length beyond the bound consists entirely of composite polynomial values. Take a positive shift larger than the bound and divisible by the product of the initial values F(1), …, F(length). Then F(i) divides F(i + shift), and the latter is strictly larger. Lean 4.33.1 verified both the proper divisors and the identity F(k) + k³ = (k + 1)³ used in the desk statement. This elementary argument gives no primality assertion about either end of the interval. [Lean proof](CompositeIntervals.lean)
