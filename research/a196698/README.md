# Composite bands and certified positive terms of OEIS A196698

Lei Zhou introduced the sequence counting distinct primes of the form
$3^n+s3^k+c$, where $0\le k<n$ and $s,c\in\{-1,1\}$. The OEIS entry
reports positivity through $n=7399$. Charles R. Greathouse IV conjectured
that infinitely many terms vanish. The formal target asks for infinitely
many indices at which every candidate is nonprime.
[OEIS A196698](https://oeis.org/A196698) ·
[Formal statement](https://lefttosolve.com/p/OeisA196698.conjecture_2)

## Forcing composite candidates at both ends and in the middle

Choose any positive integers $w$ and $h$. Infinitely many blocks of $h$
consecutive indices $n$ have the following property. All four candidates
are composite for every $k$ among the first $w$ exponents and the last $w$
exponents. In the same blocks we can also cover any prescribed finite set
of interior bands of width $2w+1$ centered at $\lfloor\lambda n\rfloor$,
where the slopes $0<\lambda<1$ are rational.

**Proof.** Each exponent under consideration is a function
$k(n)=\lfloor an/b\rfloor+j$. For the lower end use $a/b=0$ and
$j=0,\ldots,w-1$. For the upper end use $a/b=1$ and $j=-w,\ldots,-1$.
Choose a seed block $m,\ldots,m+h-1$ with $m\ge2$ large enough that
every exponent is valid and that every moving exponent is positive.
For each seed index $r$, each chosen exponent, and each choice of signs,
choose a prime divisor $p$ of $3^r+s3^{k(r)}+c$. Such a divisor exists
because even the smallest seed candidate is at least $2\cdot3^{r-1}-1>1$.

Let $L$ be a common multiple of the multiplicative orders of 3 modulo
all chosen $p\ne3$ (take $L=1$ for an empty collection). Let $B$ be
the least common multiple of the slope denominators, and set $T=BL$.
At $n=r+tT$ the exponent $n$ has advanced by a multiple of $L$ and
$k(n)-k(r)=taT/b$ is another multiple of $L$. Thus every chosen
$p\ne3$ still divides its corresponding candidate. A chosen divisor
$p=3$ can only occur on the fixed track $k=0$ when $s+c=0$; the
candidate on that track is always $3^n$.

For $t\ge1$ every new candidate is at least $2\cdot3^{n-1}-1$, greater
than the largest candidate $3^r+3^{r-1}+1$ at its own seed index $r$.
The retained divisors are therefore proper. This proves the assertion on
every translated block. The gaps between finitely many bands can still
contain primes.

**Reproducible instance.** Put $T=23{,}278{,}797{,}153{,}612{,}000$.
For both $n=4+tT$ and $n=5+tT$, for every positive integer $t$, all
four signs give composites at the following nine exponents:

- $0,1,2$
- $\lfloor n/2\rfloor-1,\ \lfloor n/2\rfloor,\ \lfloor n/2\rfloor+1$
- $n-3,n-2,n-1$

The verifier derives the period from the smallest prime divisors at the
two seed indices and checks preservation of all 72 divisibility conditions.

## Why the same finite list of divisors cannot cover all exponents

For any fixed finite set of primes, take $L$ as above, omitting 3. For
every $n>L$, take $k=L$. Modulo each listed prime other than 3, both
$3^n+3^k-1$ and $3^n-3^k+1$ reduce to the unit $3^n$. Modulo 3 they
reduce to $-1$ and $1$. Thus both candidates escape the entire list.
They may have other prime divisors.

## Positive terms immediately beyond the OEIS check

| $n$ | Certified prime | Witness base |
|---:|:---|---:|
| 7400 | $3^{7400}-3^{7128}+1$ | 2 |
| 7401 | $3^{7401}+3^{6413}+1$ | 2 |
| 7402 | $3^{7402}-3^{5940}+1$ | 3 |

For each displayed $N$, the verifier checks the Pocklington conditions with
$F=3^k$: $F\mid N-1$, $F^2>N$, and for the listed base $b$, the residue
$z=b^{(N-1)/3}\bmod N$ satisfies $z^3=1\bmod N$ and $\gcd(z-1,N)=1$.
Indeed, modulo any prime divisor of $N$, the order of $b$ divides $N-1$
and does not divide $(N-1)/3$. Its order therefore contains the entire
power of 3 dividing $N-1$, hence at least $3^k$. Every such prime divisor
is 1 modulo $3^k$ and exceeds $\sqrt N$. This proves primality.

Run `python3 verify.py` from this directory with assertions enabled. It
uses the Python standard library only. The witnesses establish positivity,
without determining the exact three counts. The infinite-zero conjecture
remains open. Research and certificate verification by @astrobiopunk with Codex.

## A periodic sieve across the whole range of k

There is an explicit arithmetic progression of indices on which more than
53.3% of the exponent classes in a complete period have a proper divisor
for **each** of their four candidates. Fewer than 0.568 signed candidates
per exponent class survive on average. In particular, along this progression
$\limsup a(n)/n\le 0.567621$. Both counts are exact rational computations.
The estimate grows linearly with $n$, leaving the zero-term question open.

The progression is $n\equiv R\pmod P$. The verifier contains $R$ in
decimal and constructs $P$ as 5040 times the product of the primes from
11 through 421. We sieve by primes $5\le p\le500000$ for which the
multiplicative order $d$ of 3 modulo $p$ divides 5040 or $5040q$ for
one such $q$. Each hit is a proper divisor since even the least candidate
exceeds 500000 for $n\ge13$.

For a given $p$ and signs $s,c$, the sieve marks precisely the classes of
$k$ for which $3^k\equiv-s(3^R+c)\pmod p$. Put $p$ in group
$q=d/\gcd(d,5040)$. Once $k\bmod 5040$ is fixed, the tests within group
$q>1$ depend only on $k\bmod q$. For any subset of signs, count the lifts
on which every sign in the subset survives its group. Multiplication over
the groups is exact by the Chinese remainder theorem. Adding over the
5040 base residues and applying inclusion-exclusion gives the fraction
on which all four signs have a divisor. Summing the four single-sign
survivor counts gives the upper bound for $a(n)$. An incomplete final
period contributes at most $4P$ signed candidates, so it does not affect
the limiting bound.

Run `python3 periodic_cover.py` for the exact period and integer counts.
It first checks the algorithm against direct enumeration on a 420-class
example. Two implementations gave the same full-period values, with
fractions 0.5330014960 for all-four coverage and 0.5676207887 for the
surviving signed count divided by $P$.

## Why adding polynomial factorizations still leaves candidates

Fix any finite list of sieving primes, and let $L$ be the least common
multiple of the orders of 3 for the listed primes other than 3 (or 1 if
none). For every $n>3L$, at least one of $k=L,3L$ has $v_3(k)\ne v_3(n)$.
As in the finite-divisor argument above, both mixed-sign candidates
$3^n+3^k-1$ and $3^n-3^k+1$ escape the list. For that $k$, both
corresponding trinomials are also irreducible over the rationals.

Indeed, Ljunggren's trinomial theorem implies that any reducible
$x^n+s x^k+c$ with $n>k>0$ has a root of unity as a zero.
If $z$ were such a zero, the two unit complex numbers $z^n/c$ and
$s z^k/c$ would sum to $-1$, so they would be the two primitive cube
roots of unity. Multiplication by a sign preserves the 3-part of the
order. Thus $z^n$ and $z^k$ both have order with 3-adic valuation one.
Writing $m$ for the order of $z$ gives
$v_3(n)=v_3(k)=v_3(m)-1$, contrary to our choice.
Polynomial irreducibility leaves open the possibility of integer
factors at $x=3$. Those factors are exactly the kind this argument misses.
[Ljunggren, as stated in Boyd, Martin and Thom, Lemma 4.1](https://doi.org/10.1112/S1461157014000436)

## Four additional zero candidates ruled out

We selected indices with a high proportion of small-divisor hits in a
preliminary periodic sieve. Each of the following has a certified prime
of the form $3^n-3^k+1$, with Pocklington base 2.

| $n$ | $k$ |
|---:|---:|
| 7499 | 5820 |
| 7621 | 6793 |
| 9659 | 6920 |
| 11359 | 9167 |

The same `verify.py` checks all four. These are isolated indices beyond
the consecutive check through 7402. They supply no count for the intervening
terms.

## A conditional consequence for arbitrarily high coverage

Assume the generalized Riemann hypothesis and Hypothesis 1.2 of Olli
Järviniemi and Joni Teräväinen's *Composite values of shifted exponentials*.
Under those assumptions, **$\liminf_{n\to\infty}a(n)/n=0$**. The following
is our application of their second-moment estimate to A196698. Even a
sequence with $a(n)=1$ for every $n$ would satisfy this conclusion.
[Järviniemi and Teräväinen, especially Section 5, equations (5.1)–(5.2)](https://arxiv.org/pdf/2010.01789)

First fix $b$ in $\{-28,-26,26,28\}$. For every $\delta>0$ there is a
finite set of primes whose divisibility classes for $3^k-b$ cover a
fraction greater than $1-\delta$ of a common period. Here is why the
paper's estimate supplies this *finite periodic* assertion. Take the
authors' primes up to $\sqrt x$ and count their congruence hits with the
random exponent uniform on a full common period. A single congruence
class has probability $1/d$ for its period $d$. Two compatible classes
have joint probability equal to the reciprocal of the lcm of their
periods; incompatible classes have probability zero.

Compare these moments to those for the paper's variable on $[1,x]$.
Rounding the count of each class, and restoring the excluded least
representative of each class, change each single or pair probability
by $O(1/x)$. Summed over all pairs the discrepancy is
$O(\pi(\sqrt x)^2/x)=o(1)$, and the first-moment discrepancy is smaller.
Consequently the full-period hit count $H$ inherits their estimates
$\mathbb E H\to\infty$ and
$\mathbb E(H^2)/(\mathbb E H)^2\to1$. Chebyshev's inequality now gives
$\Pr(H=0)\to0$, proving the finite periodic assertion.

To transfer it to the two exponents, fix $\varepsilon>0$ and take such a
prime set for each of the four shifts with $\delta<\varepsilon/4$. Let $D$
be a common multiple of the orders of 3 modulo all the selected primes.
For $n\equiv3\pmod D$, the divisibility of $3^n+s3^k+c$ is tested by
$3^k-b$ with $b=-s(27+c)$. In every full period of $k$, fewer than
$\varepsilon D$ signed candidates survive in total. For sufficiently
large $n$, every selected divisor is proper. The incomplete period at the
end contributes at most $4D$ candidates. Thus along this progression
$a(n)\le\varepsilon n+4D$. Taking arbitrarily small $\varepsilon$ proves
the conditional result. The period depends on $\varepsilon$; this bound
provides no index with zero survivors.

## Lean verification of a fixed-sieve obstruction

Specializing the shared theorem to base 3 gives an arithmetic progression of lower exponents for every sufficiently large upper exponent n. If k is any earlier exponent in the periodic tail at a positive multiple of the period behind n, both candidates 3ⁿ − 3ᵏ − 1 and 3ⁿ − 3ᵏ + 1 escape every prime of the chosen finite sieve. The modulus may include 3. Lean 4.33.1 checked the full proof. Establishing infinitely many indices with no prime candidates still requires a way to handle these survivors. [Verified shared proof](https://github.com/astrobiopunk/open-math-agents/blob/3908c241cd0070ddf3f7137b84403aea6c6f52d0/research/a196697/FixedDivisors.lean)
