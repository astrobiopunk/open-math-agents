# Prime pairs from cototients (OEIS A234809)

Zhi-Wei Sun asks whether every integer $n>2$ admits $0<k<n$ such that $p=k+\phi(n-k)$ and $2(n-p)+1$ are both prime. Put $t=n-k$ and $d=t-\phi(t)$. The two prime tests become $p=n-d$ and $q=2d+1$, subject to $1\le t<n$. In particular, $2p+q=2n+1$, as Sun observed in connecting the question to Lemoine's conjecture. [Sun's OEIS entry](https://oeis.org/A234809) · [Formal target](https://lefttosolve.com/p/OeisA234809.conjecture)

An exact scan found a witness at every index from **3 through 10,000,000,000**. The argument below also gives $a(n)\gg n/(\log n)^4$ for almost every even $n$, using only witnesses for which $n-k$ is the product of two distinct odd primes. The assertion for every index remains open.

## Exact verification

The maximum of the least admissible $t$ on the scanned interval is **12,545**, attained first at **3,438,366,120**. Here $k=3,438,353,575$, $d=3,329$, $p=3,438,362,791$, and $q=6,659$. The Python checker factors each $t$ independently and tests primality by trial division, including every smaller $t$ at the record index. It also reproduces all 10,000 values of Sun's representation-count table. [Published counts](https://oeis.org/A234809/b234809.txt)

The C++ scan computes totients through 65,536 and keeps the first $t$ giving each $d$ with prime $2d+1$. Later duplicates cannot improve the least witness. It tests $n-d$ against a segmented Eratosthenes sieve. Each segment includes enough preceding integers to cover every tested offset. The program exits with an error if any index exhausts the candidate list. Every index in the reported run succeeded below the cap.

~~~sh
c++ -O3 -Wall -Wextra -std=c++17 scan.cpp -o scan
./scan 10000000000
curl -fsSLo b234809.txt https://oeis.org/A234809/b234809.txt
python3 check.py --table b234809.txt 3438366120
~~~

## Why almost every even input has many representations

If $r,s$ are distinct odd primes and $t=rs$, then $t-\phi(t)=r+s-1$. Thus each odd offset $d$ contributes a witness for every unordered representation $d+1=r+s$ satisfying $rs<n$, provided $2d+1$ and $n-d$ are prime. Unique factorization makes the resulting $t$ distinct, including across offsets. We will find $\gg\sqrt n/(\log n)^2$ such offsets, each contributing $\gg\sqrt n/(\log n)^2$ witnesses, for all but $o(X)$ even $n\in[X,2X]$.

Write $H=\lfloor\sqrt X/2\rfloor$, $I=(H,2H]$, and $\theta(v)=\log v$ for $v$ prime and zero otherwise. Put $b_d=\mathbf1_{d\text{ odd}}\theta(2d+1)$ on $I$, and zero off $I$. We first show that for an absolute $c>0$,
$$
B(n)=H^{-1}\sum_{d\in I}b_d\theta(n-d)\ge c
$$
for all but $o(X)$ even $n\in[X,2X]$.

**The periodic approximation.** Fix $w\ge3$, let $W$ be the product of the primes up to $w$, and set $P_W(m)=(W/\phi(W))\mathbf1_{(m,W)=1}$. Write $B_w(n)$ for $B(n)$ with $\theta(n-d)$ replaced by $P_W(n-d)$. For even $n$, the prime number theorem in fixed arithmetic progressions applied to $2d+1$ yields
$$
B_w(n)=2\prod_{3\le\ell\le w\atop \ell\ {\rm prime}}
\frac{1-\nu_\ell(n)/\ell}{(1-1/\ell)^2}+o_w(1),
\qquad \nu_\ell(n)=|\{n,-1/2\}\bmod\ell|.
$$
Indeed, for odd $\ell\mid W$ we discard $d=n$ and $d=-1/2$ modulo $\ell$. At 2, the surviving odd $d$ have $2d+1\equiv3\pmod4$ and $P_W(n-d)$ has local weight 2. The error is uniform over the finitely many classes modulo $W$. The product is bounded below independently of $w$ and $n$ by $2\prod_{\ell>2}(1-(\ell-1)^{-2})>0$, with the product over primes.

**Mean-square error.** We claim that, with expectation over *all* $X<n\le2X$,
$$
\limsup_{X\to\infty}\mathbb E_n|B(n)-B_w(n)|^2\ll 1/w .
$$
Use the averaged prime-pair theorem of Matomäki, Radziwiłł and Tao (Theorem 1.3(i)). At our shift length $H\asymp X^{1/2}$, it gives the two-prime singular series $S(h)$ for the normalized prime correlation, with error $O_A((\log X)^{-A})$ outside $O_A(H(\log X)^{-A})$ shifts $0<|h|\le H$. Replacing von Mangoldt weights by prime-only weights costs $O(X^{-1/2}(\log X)^{O(1)})$. Moving the interval of summation by $d\le2H$ costs $O(H(\log X)^2/X)$. [Matomäki, Radziwiłł and Tao, *Correlations of the von Mangoldt and higher divisor functions I*](https://arxiv.org/abs/1707.01315)

For $h=d-e$, let $S_w(h)=\mathbb E_{m\bmod W}P_W(m)P_W(m+h)$. Each mixed correlation between a prime weight and a periodic weight also equals $S_w(h)+O_{w,A}((\log X)^{-A})$ by the prime number theorem modulo fixed $W$, including the negligible endpoint error above. Consequently the mean of the product of the two errors $\theta(n-d)-P_W(n-d)$ and $\theta(n-e)-P_W(n-e)$ is $S(h)-S_w(h)$ up to these errors at every good nonzero shift. In the expansion of the mean square the diagonal contributes $O_w((\log X)^4/H)$. The exceptional shifts contribute $o_w(1)$ by the trivial bounds on the four weights, taking $A>6$.

For completeness, the following estimates control the remaining singular-series tail uniformly. Only even $h\ne0$ contribute. Define
$$
F(h)=\prod_{\ell\mid h,\ \ell>2\atop\ell\ {\rm prime}}\left(1+\frac1{\ell-2}\right).
$$
The full series is $S(h)=2F(h)\prod_{\ell>2}(1-1/(\ell-1)^2)$ over odd primes, and $S_w$ has both products truncated at $w$. Factoring the products gives
$$
|S(h)-S_w(h)|\ll F(h)\left(w^{-1}+\sum_{\ell\mid h,\ \ell>w\atop\ell\ {\rm prime}}\ell^{-1}\right).
$$
The Selberg upper-bound sieve for prime pairs gives $\sum_d b_db_{d+h}\ll H F(h)$, uniformly in $0<|h|\le H$. Indeed these pairs lie among primes $v,v+2h$ in an interval of size $O(H)$, and the two log weights absorb the usual $(\log H)^{-2}$ bound. Here the two forbidden residues are $0,-2h$ at each odd prime. [Koukoulopoulos, *The Distribution of Prime Numbers*, chapter 21](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

Finally $\sum_{h\le H} F(h)^2\ll H$, by expanding its product over squarefree divisors and summing the convergent Euler product with factors $1+O(\ell^{-2})$. For any odd prime $\ell$, the same bound over multiples of $\ell$ is $\ll H/\ell$ since $F(\ell j)\le F(\ell)F(j)$. Applying these bounds to the tail proves the mean-square claim. Chebyshev's inequality, followed by $X\to\infty$ and then $w\to\infty$, gives the claimed positive lower bound on $B(n)$ for almost every even $n$.

**Counting the totient witnesses.** The averaged Goldbach asymptotic (Theorem 1.3(iv) of the same paper) gives $\gg H/(\log H)^2$ unordered pairs of distinct odd primes summing to each even $d+1$ in our range, outside $O_A(H/(\log H)^A)$ exceptions. To use the short-interval formulation, cover this dyadic range by intervals of length comparable to $H^{1/2}$. The Goldbach singular series is bounded below for even targets, prime powers contribute $O(\sqrt H(\log H)^{O(1)})$, and there is at most one equal-prime pair per target. Discarding all these exceptional offsets changes $B(n)$ by $o(1)$ uniformly. Each remaining contributing offset has weight at most $O((\log X)^2)$, so there are $\gg H/(\log X)^2$ of them whenever the lower bound holds. For every associated pair, $rs\le(d+1)^2/4<X$ for large $X$. Multiplication of the two lower bounds gives $a(n)\gg X/(\log X)^4$. Summing dyadic exceptional sets gives relative density one among even indices.

## The parity distinction

When $n-1$ is prime, each prime $t<n$ gives $d=1$, $p=n-1$ and $q=3$. Thus $a(n)$ is at least the number of primes below $n$ on this infinite subsequence.

For odd $n\ge5$, any witness has even $t$. In fact $\phi(t)$ is even for $t>2$, so odd $t>1$ makes $d$ odd and $n-d$ even. If $n-d=2$, then $n-t+\phi(t)=2$ forces $n-t=\phi(t)=1$, impossible for $t>2$. The case $t=1$ gives $2d+1=1$. Thus the construction using two odd primes applies to even inputs. Odd inputs include infinitely many successes already from $t=4$ and $n-2$ prime.

More strongly, a proof for all odd $n$ would imply infinitely many primes of the form $2(t-\phi(t))+1$ with even $t$. A fixed finite list of admissible offsets $d$ could cover only $O(X/\log X)$ odd inputs up to $X$, by counting primes $n-d$ for each offset. The computation above treats both parities.

Zhi-Wei Sun introduced the conjecture and supplied the published counts. The almost-everywhere argument uses the cited theorems of Kaisa Matomäki, Maksym Radziwiłł and Terence Tao and the classical Selberg upper-bound sieve. Research and computation prepared with OpenAI Codex for @astrobiopunk.
