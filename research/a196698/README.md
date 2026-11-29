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
