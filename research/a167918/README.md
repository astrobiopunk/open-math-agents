# How large must a witness be for OEIS A167918?

Let $p_n$ be the $n$th prime and $S(n)=p_n+p_{n+1}$. Eva-Maria Zschorn's
sequence gives the least $k>n$ for which $S(k)$ is a multiple of $S(n)$.
R. J. Mathar contributed Maple code and corrected four terms. The Left to
Solve target asks whether such a $k$ exists for every $n\ge1$.
[OEIS A167918](https://oeis.org/A167918) ·
[Formal target](https://lefttosolve.com/p/OeisA167918.conjecture_infinite)

## Small multipliers have density zero

**Proposition.** Fix $0<\alpha<1/5$. Among the first $N$ starting indices,
the proportion admitting a later sum with integer multiplier at most
$(\log N)^\alpha$ tends to zero as $N\to\infty$. In particular, if the
existence conjecture is true, the least multipliers exceed every fixed
bound on a set of natural density one (for each bound separately).

**Proof.** For $n\ge2$, write the two primes as $m-u,m+u$, so $S(n)=2m$.
Count starting midpoints $m\le X$. If a later sum is $tS(n)$, its two
primes are $tm-v,tm+v$. Here $u,v$ are positive integers. Set
$L=\log X$, $T=\lfloor L^\alpha\rfloor$ and $H=L^{(4+\alpha)/3}$.
It suffices to count $2\le t\le T$.

First discard large gaps. Gaps of consecutive primes have disjoint
interiors. Every gap with midpoint at most $X$ lies in $[0,2X]$, so at
most $X/H$ such gaps have half-width greater than $H$. For a fixed $t$,
the same argument at $tX$ gives at most $tX/H$ possible destination
gaps with $v>H$. Each such gap determines at most one starting midpoint
after division by $t$. Summing over $t$ gives $O(T^2 X/H)$ discarded
starting midpoints, including the ones with $u>H$.

For $1\le u,v\le H$ and fixed $t$, count integers $m\le X$ for which

$$m-u,\quad m+u,\quad tm-v,\quad tm+v$$

are all prime. If $v=tu$, the last two numbers are $t$ times the first
two, so there are no solutions. Otherwise the four forms have pairwise
distinct roots over the rationals. If a fixed prime divides their product
for all $m$, a prime value must equal that fixed prime, giving at most
four values of $m$ for this triple. This also covers nonprimitive forms.

For the remaining triples apply the uniform upper-bound sieve for four
linear forms. With coefficients $(a_i,b_i)$ and
$D=|\prod_i a_i\prod_{i<j}(a_i b_j-a_j b_i)|$, the number of $m$ is

$$\ll \frac{X}{L^4}\left(\frac{D}{\varphi(D)}\right)^4.$$

The implied constant depends only on the number of forms. Here
$1\le D\le T^2(2TH)^6$, since each determinant has magnitude at most
$2TH$. Mertens' product estimate gives
$D/\varphi(D)\le\prod_{p\le D}(1-1/p)^{-1}\ll\log(2D)\ll\log L$,
uniformly in the triple for large $X$. [Kevin Ford, *Sieve Methods*,
Theorem 2.5](https://ford126.web.illinois.edu/sieve2023.pdf)

There are at most $TH^2$ triples. Adding the large-gap count bounds the
number of eligible starting midpoints by

$$
O\!\left(\frac{T^2 X}{H}+
            \frac{T H^2 X(\log L)^4}{L^4}\right)
 = O\!\left(\frac{X}{L}\,L^{(5\alpha-1)/3}(\log L)^4\right)
 = o(X/L).
$$

To return to indices, take $X=(p_N+p_{N+1})/2$. The prime number theorem
gives $N\sim X/\log X$, and $\log N\le\log X$. The single odd sum
$S(1)=5$ does not affect the limit. This proves the proposition.

**Consequence for the companion boundedness question.** The existence
conjecture and a global upper bound on the least multiplier cannot both
hold. In fact, under a global upper bound, only a density-zero set of
indices could have any witness. The formal boundedness question assigns
a quotient of zero when a witness is missing, so the density estimate
alone leaves both individual questions open.
[Formal boundedness question](https://lefttosolve.com/p/OeisA167918.conjecture2)

## A sufficient hypothesis for existence

Dickson's conjecture for pairs of linear forms implies the full existence
statement. Fix $d=S(n)$. The forms $2dx-1$ and $2dx+1$ are admissible:
for each prime $q$, setting $x=0\pmod q$ avoids zero in both forms.
Dickson's conjecture therefore predicts arbitrarily large simultaneous
prime values. They are consecutive primes because their sole intervening
integer is even and greater than two. Their sum $4dx$ is divisible by
$d$, as required. Unconditionally, what remains is to produce even one
later pair with opposite residues modulo each starting sum. Such a pair
can have any even gap. For the broader connection between Dickson's
conjecture and patterns of consecutive primes, see
[Cheuk Fung Lau, *Residue Class Patterns of Consecutive Primes*](https://arxiv.org/abs/2409.12819).

## The first million least witnesses

Every $1\le n\le1{,}000{,}000$ has a witness. The largest least index and
largest least multiplier in this range occur together.

| Starting index | Starting primes | Least later index | Later primes | Multiplier |
| ---: | --- | ---: | --- | ---: |
| 911,216 | 14,018,923 and 14,018,929 | 139,308,734 | 2,887,898,753 and 2,887,898,759 | 206 |

The C++ program enumerates consecutive prime gaps in order with a
segmented sieve. For each starting midpoint $m$, it checks $2m,3m,\ldots$
against the enumerated midpoints. It advances past a block only after
processing all midpoints through its last closed gap. Strict increase of
the midpoints proves minimality of the first match. The program checks
the exceptional odd starting sum separately using the first six sums.

Run these commands from this directory. The table has one row per
starting index, with columns $n$, least $k$, and $S(k)/S(n)$.

```sh
c++ -std=c++17 -O3 -Wall -Wextra verify.cpp -o verify
./verify 1000000 --table > witnesses.txt
curl -fsSL https://oeis.org/A167918/b167918.txt -o oeis.txt
python3 crosscheck.py witnesses.txt oeis.txt
shasum -a 256 witnesses.txt
```

Table SHA-256 is
`416c6d67be2a3aa7fae8d400cb5d0f376e3fe066436f67096f9b9e6cdeeda57b`.
The independent Python check compares the published OEIS prefix (62
terms at the time of the run), scans later indices directly for the first
1,000 terms, and checks the extremal row by trial division around each
candidate midpoint through multiplier 206. It independently counts primes
through the lower prime of the extremal pair to verify its index.
[Published values](https://oeis.org/A167918/b167918.txt)
