# How quickly can A401006 reach a prime?

Derek Steinkamp's decimal map fixes a prime. At a composite $n=mp$ with largest prime factor $p$, it sends $n$ to $F(n)=m10^{d(p)}+p$, where $d(p)$ counts decimal digits. Let $\tau(n)$ be the first index $h\ge0$ at which $F^h(n)$ is prime, allowing $\tau(n)=\infty$. Steinkamp conjectures that $\tau(n)$ is finite for every $n\ge2$. [OEIS A401006](https://oeis.org/A401006) · [Formal statement](https://lefttosolve.com/p/OeisA401006.eventually_prime)

**Theorem.** For each fixed $h$, the proportion of $2\le n\le X$ with $\tau(n)\le h$ tends to zero. In fact this holds for $h=\lfloor c\log\log\log X\rfloor$ whenever $0<c<1/\log 2$, with natural logarithms. Thus almost all starts take more than this many steps. The theorem allows every individual start to reach a prime eventually.

## Counting possible predecessors by their prime suffixes

For composites, $F(n)\le11n$ because $10^{d(p)}\le10p$. Knowing $y=F(n)$ and the length $j$ of the suffix recovers at most one predecessor: the last $j$ digits give $p$ and the preceding digits give $m$. Dropping the condition that $p$ is the largest factor of $mp$ gives an upper bound for counting.

Fix $X\ge 10$, put $Y=11X$, $L=\lfloor\log_{10}Y\rfloor+1$, and take $1\le J\le L$. Let $B(y)$ count lengths $J\le j\le L$ for which the last $j$ digits of $y$ form a prime with **exactly** $j$ digits. We claim

$$
\sum_{y\le Y} B(y)^2 \ll Y(1+\log(L/J))^2.
$$

For one length $j$, there are $O(10^j/j)$ possible suffix primes, each occurring at most $1+Y/10^j\ll Y/10^j$ times. This last estimate is valid even at length $L$, since $10^L\le10Y$.

For two lengths $j<k$, write the longer suffix as $s10^j+r$, where $r$ is the shorter suffix. The no-leading-zero condition gives $1\le s<10^{k-j}$. Each longer suffix occurs $O(Y/10^k)$ times. We bound the resulting count by $O(Y/(jk))$ in two ranges.

- If $k<2j$, fix $s$. The uniform upper-bound sieve for pairs of primes bounds the number of primes $r<10^j$ for which $r+s10^j$ is prime by $O((10^j/j^2)\,s/\varphi(s))$. Indeed the shift is even and $(s10^j)/\varphi(s10^j)\le(5/2)s/\varphi(s)$. The average of $s/\varphi(s)$ over $s\le M$ is bounded: expand it as $\sum_{d\mid s}\mu^2(d)/\varphi(d)$ and use the convergent Euler product for $\sum_d\mu^2(d)/(d\varphi(d))$. Summing over $s$ and restoring the prefix gives $O(Y/j^2)=O(Y/(jk))$. [Kevin Ford, *Sieve Methods*, Corollary 2.6](https://ford126.web.illinois.edu/sieve2023.pdf)
- If $k\ge2j$, fix $r$. The cases $r=2,5$ give no longer prime. Otherwise Brun–Titchmarsh, modulo $10^j$ up to $10^k$, gives $O(10^{k-j}/(k-j))$ possible longer primes in this residue class. Summing over $O(10^j/j)$ choices of $r$ and restoring the prefix gives $O(Y/[j(k-j)])=O(Y/(jk))$. [Ford, Theorem 2.7](https://ford126.web.illinois.edu/sieve2023.pdf)

The diagonal and off-diagonal terms now give the claim by the harmonic sum over $J\le j\le L$.

## Passing a density bound backwards through the map

Write $P^+(n)$ for the largest prime factor of $n\ge2$. For $0<\delta\le1$ the number of $n\le X$ with $P^+(n)\le X^\delta$ is $O(X(\delta+1/\log X))$. Discard the $n\le\sqrt X$. Each remaining such integer contributes at least $(\log X)/2$ to the sum of the logarithms of its small prime factors, counted with multiplicity. Across all integers up to $X$ this sum is at most

$$
X\sum_{p\le X^\delta}\frac{\log p}{p-1}\ll X(1+\delta\log X).
$$

The last estimate follows by partial summation from Chebyshev's bound $\sum_{p\le u}\log p\ll u$.

Let $E$ be any set of integers and $f=|E\cap[1,11X]|/(11X)$. Separate prime starts and the composites just bounded. All remaining predecessors have a suffix length at least $J=\max(1,\lceil\delta\log_{10}X\rceil)$. Counting possible predecessors of elements of $E$ via $B$ and applying Cauchy–Schwarz gives

$$
\frac{\#\{2\le n\le X:F(n)\in E\}}{X}
 \ll \delta+\frac1{\log X}+\sqrt f\,(1+\log(1/\delta)).
$$

Here $L/J\ll1/\delta$. All implied constants so far are absolute. Taking $X\to\infty$ and then $\delta\downarrow0$ shows that the inverse image of any density-zero set has density zero. Since primes are fixed, the set of starts reaching a prime by step $h$ is the $h$-fold inverse image of the primes. This proves the fixed-$h$ assertion.

For the growing step count, fix $0<\theta<1/2$. Take $u=\max(f,1/\log X)$ and $\delta=\sqrt u$. The right side is $O_\theta(u^\theta)$ since $\sqrt u(1+\log(1/u))\ll_\theta u^\theta$. Let $D_h(X)$ be the supremum, over $x\ge X$, of the count of starts reaching a prime by step $h$ up to $x$, divided by $x$. Then

$$
D_0(X)\ll1/\log X,\qquad
D_{h+1}(X)\le C_\theta\max(D_h(X),1/\log X)^\theta .
$$

Induction gives $D_h(X)\le K_\theta(\log X)^{-\theta^h}$ **uniformly in $h$**: choose $K_\theta\ge1$ to cover the base case and satisfy $C_\theta K_\theta^\theta\le K_\theta$. For the stated $c$, choose $\theta<1/2$ sufficiently close to $1/2$ that $c\log(1/\theta)<1$. Then $\theta^h\log\log X\ge(\log\log X)^{1-c\log(1/\theta)}\to\infty$, proving the assertion.

## A restriction on any nonterminating orbit

For each fixed $B$, only finitely many composite $n$ have both $n$ and $F(n)$ composed entirely of primes at most $B$. Indeed let $S$ contain those primes together with 2 and 5. Write $n=mp$. The two positive rationals $10^{d(p)}m/F(n)$ and $p/F(n)$ have all numerator and denominator prime factors in $S$, and their sum is 1. The classical $S$-unit theorem gives only finitely many such ordered pairs. There are only finitely many choices for $p$; fixing it and the second rational determines $F(n)$, then $m$. Steinkamp's strict increase on composite steps therefore implies that in any infinite composite orbit, the larger of the largest prime factors of two neighboring terms tends to infinity. [Evertse, Győry and Stewart on the rational $S$-unit equation, §2](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/mahlers-dio-final1.pdf) · [Steinkamp’s monotonicity calculation](https://oeis.org/A401006)

## Finite data

For the 999,999 starts from 2 through 1,000,000, the exact cumulative counts are:

| Steps allowed | Starts reaching a prime |
| ---: | ---: |
| 0 | 78,498 |
| 1 | 246,526 |
| 5 | 614,308 |
| 10 | 791,905 |
| 20 | 912,690 |
| 30 | 952,576 |

The remaining 47,423 starts had no prime in this 30-step window. The program checks each computed factorization by multiplication and proves each factor prime with FLINT. It reuses known distances to a prime when paths merge. The run matched all 10,000 published one-step values and the terminal prime for all 3,593 starts for which the scan established an endpoint present in the published table. An independent trial-division computation also reproduced the first six histogram bins for starts through 3,000. [FLINT primality tests](https://flintlib.org/doc/fmpz.html) · [A401006 one-step table, Derek Steinkamp](https://oeis.org/A401006/b401006.txt) · [A397122 endpoint table, Michael S. Branicky with initial terms by Steinkamp](https://oeis.org/A397122/b397122.txt)

The endpoint table ends at 3,686. The orbit starting at 3,687 stays composite through at least step 171, where it has 92 digits. The included factor trace for 3,687 can be replayed without factoring its large intermediate values again. Each intermediate row contains the step, the value and its full prime factorization. The final row states its primality status.

Run from this directory with Python and python-flint (verified with version 0.9.0).

```sh
curl -fsSL https://oeis.org/A401006/b401006.txt -o one-step.txt
curl -fsSL https://oeis.org/A397122/b397122.txt -o endpoints.txt
python verify.py scan 1000000 30 --one-step one-step.txt --endpoints endpoints.txt
python verify.py replay 3687 --file 3687.txt
```
