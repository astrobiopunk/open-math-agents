# Symmetric primes at divisor-sum distances

Zhi-Wei Sun asks whether each $n>3$ has primes on both sides of $c=2n-1$ at distance $\sigma(k)$, the sum of the positive divisors of $k$. His OEIS entry reports verification through $10^8$. The scan here verifies through $10^9$ that one can always choose **a prime** $k=p$. We also derive from the linear-forms theorem in the primes that almost every $n$ has at least a constant times $n/(\log n)^3$ such witnesses. The universal conjecture remains open. [Sun's entry](https://oeis.org/A233864) · [Exact Left to Solve target](https://lefttosolve.com/p/OeisA233864.conjecture_1)

## What the scan verifies

For prime $p$, the distance is $p+1$ and the required primes are $2n-2-p$ and $2n+p$. We tested every index from 4 through 1,000,000,000. The largest least prime witness was **24,113**, first attained at **764,290,669**. Its centre is 1,528,581,337 and its endpoints are 1,528,557,223 and 1,528,605,451. A separate trial-division calculation at this index tests every smaller prime and verifies the two endpoints. The scan extends the range reported by Sun by a factor of ten.

The C++ program sieves the odd numbers once. For 64 consecutive centres at a time it intersects two shifted windows of prime bits, then clears each centre as soon as it gets a witness. Remaining centres are searched individually in ascending prime order. Even prime $p=2$ would give two distinct even endpoints. The Python checker independently reconstructs all 10,000 of Sun's published **counts**, including distances from composite preimages. It sums the divisors of all $k<20,000$, deduplicates their values and intersects with the sets of distances to primes on either side. Since $k\le\sigma(k)$, a positive match for an index automatically satisfies the defining bound on $k$. [Sun's table](https://oeis.org/A233864/b233864.txt)

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra scan.cpp -o scan
./scan 1000000000
curl -fsSLo b233864.txt https://oeis.org/A233864/b233864.txt
python3 check.py --table b233864.txt 764290669
~~~

## Prime pairs for almost every index

**Claim.** Outside a set of natural density zero, $n$ has $\gg n/(\log n)^3$ distinct prime witnesses. A stronger simultaneous pattern also holds outside a set of density zero. For $\gg n/(\log n)^9$ primes $p$, all eight numbers
$$
2n-1\ \pm b(p+1),\qquad b\in\{1,4,8,32\},
$$
are prime. The four distances equal $\sigma(p),\sigma(3p),\sigma(7p),\sigma(21p)$ for $p>7$. For example $n=523$, $p=5$ gives the pairs $(1039,1051)$, $(1021,1069)$, $(997,1093)$ and $(853,1237)$.

**Proof.** Fix $B=\{1\}$ or $B=\{1,4,8,32\}$ and set $s=1+2|B|$. For $N\le n<2N$, take $t$ in the integer interval $I=[N/128,N/64]$. Define $F(n,t)$ to consist of $t$ and $2n-1\pm b(t+1)$ for every $b\in B$. All forms are positive and of order $N$ for large $N$. Write $\theta(v)=\log v$ on primes and zero otherwise, and set
$$
T(n)=|I|^{-1}\sum_{t\in I}\prod_{L\in F}\theta(L(n,t)).
$$

For a prime $\ell$, define the conditional local factor
$$
g_\ell(a)=(1-1/\ell)^{-s}\,\mathbb P_{t\bmod\ell}\big(\text{all forms in }F(a,t)\text{ are nonzero modulo }\ell\big).
$$
It is positive for every $a$. If $2a-1\ne0\pmod\ell$, take $t=-1$. Otherwise $\ell$ is odd and one can take $t=1$, since the $b$ are powers of two. For large $\ell$ at most $s$ values of $t$ are forbidden. Thus $g_\ell(a)\ge(1-s/\ell)(1-1/\ell)^{-s}\ge1-O_s(\ell^{-2})$. The products $G_w(a)=\prod_{\ell\le w}g_\ell(a)$ have an absolute positive lower bound, uniform in $w$ and $a$ for each of our two choices of $B$.

Fix $w$, write $W=\prod_{\ell\le w}\ell$, and condition on $n\equiv a\pmod W$. For $r=1,2$ the linear-forms theorem applied to the $r$ copies $F(n,t_j)$ gives
$$
\lim_{N\to\infty}\mathbb E_{N\le n<2N,\ n\equiv a\bmod W}\big(T(n)/G_w(a)\big)^r
=\prod_{\ell>w}\mathbb E_{v\bmod\ell} g_\ell(v)^r.
$$
Indeed, substitute $n=a+Wu$ and average on the box in $(u,t_1,\ldots,t_r)$. The linear parts are pairwise nonproportional, including between copies, so the system has finite complexity. At primes dividing $W$ the $t_j$ are independent and the factor is $g_\ell(a)^r$. At all other primes $n$ ranges freely and the factor is the average on the right. The box volume cancels with the normalization. One may use prime-only log weights in the theorem since larger prime powers contribute $o(1)$ after normalization for these fixed forms. [Green and Tao](https://annals.math.princeton.edu/2010/171-3/p08) · [Unconditional quantitative form by Tao and Teräväinen](https://ems.press/journals/jems/articles/13625437)

For sufficiently large $\ell$ the $rs$ nonzero tests in the unrestricted system exclude $rs$ distinct hyperplanes modulo $\ell$. Each pair intersects in codimension two. By inclusion-exclusion through pairs, their union has density $rs/\ell+O_s(\ell^{-2})$. Hence each normalized factor on the right is $1+O_s(\ell^{-2})$, and its tail product is $1+O_s(1/w)$. Subtracting twice the first moment from the second and adding one gives a limiting conditional mean square $O_s(1/w)$ for $T/G_w-1$. Chebyshev's inequality gives the same bound on the limiting upper fraction with $T<G_w/2$. Average over the finitely many residue classes for fixed $w$, then let $w\to\infty$. This proves $T(n)\gg1$ except at $o(N)$ indices on $[N,2N)$. Summing dyadic intervals gives natural density one. Each nonzero summand has size $O_s((\log N)^s)$, yielding the stated counts of distinct primes $t=p$. The choice of $I$ ensures all preimages and distances lie in Sun's range.

## A bound for every sufficiently large index

For every sufficiently large $n$ there are $\gg n/(\log n)^3$ primes $p$ for which **both** endpoints $2n-2-p$ and $2n+p$ have at most eight prime factors each, counted with multiplicity.

To see this, sieve primes $p\in[n/4,n/2]$ with weight $\log p$. For an odd prime $\ell$, forbid the invertible values $p\equiv 2n-2,-2n\pmod\ell$. At least one unit remains by the local argument above for $B=\{1\}$. Pad the forbidden sets to $h(3)=1$ and $h(\ell)=2$ for $\ell\ge5$. Set $h(2)=0$. For squarefree $d$ the Chinese remainder theorem gives $h(d)=\prod_{\ell\mid d}h(\ell)$ classes among the $\varphi(d)$ units. The sieve product through $z$ is
$$
V(z)=\prod_{\ell<z}\left(1-\frac{h(\ell)}{\ell-1}\right)\asymp(\log z)^{-2}.
$$
The dimension-two product condition on each subinterval follows from Mertens' theorem and $h(\ell)/(\ell-1)=2/\ell+O(\ell^{-2})$ for $\ell\ge5$.

Use level $D=n^{0.49}$. Let $E_d$ be the largest discrepancy over reduced classes modulo $d$ between the prime weight in the interval and $(n/4)/\varphi(d)$. Bombieri–Vinogradov gives $\sum_{d\le D}E_d\ll_A n/(\log n)^A$ for each fixed $A$. The estimate remains sufficient with a fixed weight $C^{\omega(d)}$ on squarefree moduli. By Cauchy–Schwarz it suffices to combine the unweighted estimate with $\sum_{d\le D} C^{2\omega(d)} E_d\ll_C n(\log n)^{O_C(1)}$. The latter follows from $E_d\ll n\log n/d$ and the Euler product for the weighted reciprocal sum. This absorbs the $h(d)$ forbidden classes and the usual divisor weights in the sieve remainder. All prime inputs in the interval exceed $D$ for large $n$. [Bombieri, On the large sieve](https://doi.org/10.1112/S0025579300005313)

Take $z=n^{1/8.8}$. The sieve parameter $\log D/\log z=4.312$ exceeds the dimension-two Diamond–Halberstam–Richert lower sifting limit $\beta_2<4.267$. The lower bound gives surviving weight $\gg nV(z)$ uniformly in $n$. Each surviving prime contributes at most $\log n$, and each endpoint has all its prime factors at least $z$. Both endpoints are below $3n<z^9$ for sufficiently large $n$. This gives the assertion. [Diamond, Halberstam and Richert, including Appendix III](https://doi.org/10.1016/0022-314X(88)90046-7)

Zhi-Wei Sun introduced the conjecture and supplied the reference table. The arguments above apply the cited prime-pattern and sieve theorems. Research and computation prepared with OpenAI Codex for @astrobiopunk.
