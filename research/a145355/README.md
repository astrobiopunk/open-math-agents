# How close can a factorial be to a square?

The Left to Solve target for A145355 asks whether a constant bounds every term. This remains open. An exact scan gives a necessary lower bound of **257,957** for that constant. Two results below address Alexander R. Povolotsky's motivating questions. For every positive $n$, adding the $n$th prime to $n!$ never gives an even power. Adding the first $n$ squares to $n!$ gives a square for at most finitely many $n$. [Formal statement](https://lefttosolve.com/p/OeisA145355.conjecture) · [OEIS entry and original questions](https://oeis.org/A145355)

## The boundedness question

Write $x=\sqrt{n!}$, let $r$ be its nearest integer, and let $\|x\|=|x-r|$. For $n\ge2$, Bertrand's postulate gives a prime in $(n/2,n]$ that occurs exactly once in $n!$, so $\|x\|>0$. The sequence rounds the following ratio to the nearest integer, with halves rounded up.

$$
\frac{r}{|r^2-n!|}=\frac{1}{2\|x\|}+\frac{\operatorname{sgn}(r-x)}{2(r+x)}.
$$

This follows by factoring $r^2-x^2$ and writing $r=((r+x)+(r-x))/2$. The correction and the rounding error are uniformly bounded. Thus the formal question is equivalent to whether $\inf_{n\ge2}\|\sqrt{n!}\|>0$. For example, infinitely many solutions of the Brocard–Ramanujan equation $n!+1=m^2$ would refute it, since each gives $a(n)=m$ for positive $m$. [Berndt and Galway on the Brocard–Ramanujan equation](https://experts.illinois.edu/en/publications/on-the-brocard-ramanujan-diophantine-equation-n-1-msup2sup/)

## Prime offsets

**Theorem.** For $n\ge4$ and any prime $q\le n^2$, the number $n!+q$ is never a square.

Suppose $m^2=n!+q$. Since $8\mid n!$, the case $q=2$ is impossible and an odd $q$ must be $1\bmod8$. Both $-1$ and $2$ are then squares modulo $q$. For each odd prime $\ell\le n$ different from $q$, the congruence $m^2\equiv q\pmod\ell$ makes $q$ a nonzero square modulo $\ell$. Quadratic reciprocity now makes $\ell$ a square modulo $q$. Factoring shows that every nonzero integer of absolute value at most $n$ and coprime to $q$ is a square modulo $q$.

Choose a quadratic nonresidue $u$ modulo $q$. If $q\le n$, its least positive representative already contradicts the preceding conclusion. Otherwise take the $n+1$ least nonnegative representatives of $0,u,\ldots,nu$ and partition $[0,q)$ into $n$ half-open intervals of equal length. Two of the representatives lie in the same interval. Subtracting in order of their indices gives $bu\equiv a\pmod q$ with $1\le b\le n$ and $0<|a|<q/n\le n$. Both $a$ and $b$ are squares modulo $q$, so their quotient $u$ is a square. This proves the theorem.

For the $n$th prime $p_n$, Rosser and Schoenfeld give $p_n<n(\log n+\log\log n)<n^2$ for $n\ge6$. Also $p_4=7$ and $p_5=11$. The remaining three values of $n!+p_n$ are $3,5,11$. This proves the even-exponent case of Povolotsky's third question for every positive index. Odd prime exponents remain to be treated. [Rosser and Schoenfeld, inequality (3.13)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf)

## Polynomial-size gaps

**Theorem.** Fix $0<K<4\sqrt e$. For all sufficiently large $n$, if $A=m^2-n!$ and $0<|A|\le n^K$, then $A$ is a positive square. In particular, the distance from $n!$ to the square immediately below eventually exceeds $n^K$.

Write $A=dt^2$ with $d$ signed and squarefree. Put $y=n/16$. Uniformly for primes $p\le y$ and large $n$, we have $p^{v_p(n!)}>|A|$. For $p\le\sqrt n$ the left side is at least $2^{\lfloor\sqrt n\rfloor}$, while for $\sqrt n<p\le y$ it exceeds $n^8$ since $v_p(n!)\ge16$. At $p=2$ we even have $2^{v_2(n!)}>8|A|$.

Consequently $v_p(A)=v_p(m^2)$ is even at every prime $p\le y$. Dividing $m^2=n!+dt^2$ by $p^{v_p(A)}$ shows that $d$ is a nonzero square modulo each odd $p\le y$. At $p=2$ the divided equation holds modulo 8 with both remaining square factors odd, so $d\equiv1\pmod8$.

If $d\ne1$, it is a fundamental discriminant and its Kronecker character $\chi=(d/\cdot)$ is nonprincipal and primitive of squarefree conductor $Q=|d|\le n^K$. We have $\chi(p)=1$ for every $p\le y$, including 2. Choose $\max(1,K/4)<u<\sqrt e$ and put $X=\lfloor y^u\rfloor$. Every integer whose prime factors are at most $y$ contributes 1 to the character sum. There are at most $X\sum_{y<p\le X}1/p$ remaining integers up to $X$. The prime reciprocal sum is $\log u+o(1)$ by Mertens' theorem, giving

$$
\sum_{j\le X}\chi(j)\ge X(1-2\log u-o(1)).
$$

The coefficient tends to a positive constant. For each integer $r\ge2$ and $\eta>0$, Burgess's bound for cubefree conductors gives

$$
\left|\sum_{j\le X}\chi(j)\right|\ll_{r,\eta}X^{1-1/r}Q^{(r+1)/(4r^2)+\eta}.
$$

If $X>Q$, sum the complete periods first and apply the bound to the remainder. Choose $r$ large enough that $K(r+1)/(4r)<u$, then $\eta$ small enough that $K((r+1)/(4r^2)+\eta)<u/r$. The upper bound is $o(X)$ uniformly for $Q\le n^K$, a contradiction. Hence $d=1$.

The argument uses Vinogradov's smooth-number method and Burgess's character-sum estimate. For the earlier finiteness result for a fixed positive nonsquare offset, see Ulas's account of Dąbrowski's theorem. [Burgess bound and references](https://arxiv.org/abs/2511.17778) · [Vinogradov's argument](https://terrytao.wordpress.com/2009/08/18/the-least-quadratic-nonresidue-and-the-square-root-barrier/) · [Ulas](https://doi.org/10.1017/S0004972712000512)

**Application to Povolotsky's second question.** The offset $S_n=1^2+\cdots+n^2$ satisfies $S_n\le n^3$. Taking $K=3$, any sufficiently large solution of $n!+S_n=m^2$ would require $S_n$ itself to be a square. The classical cannonball theorem gives precisely two positive indices with this property, 1 and 24. Thus there are at most finitely many solutions to Povolotsky's equation. The proof supplies no numerical cutoff to connect with the finite search reported on OEIS. Also, even a polynomial lower bound on every absolute gap would be much smaller than the scale $\sqrt{n!}$ relevant to boundedness of A145355. [Anglin's proof of the cannonball theorem](https://doi.org/10.1080/00029890.1990.11995558)

## Reproducing the exact computation

For $q=\lfloor\sqrt{n!}\rfloor$ and $s=n!-q^2$, round the root up exactly when $s>q$. The absolute gap is then $2q+1-s$, and otherwise it is $s$. With that gap $g$, the sequence value is $\lfloor(2r+g)/(2g)\rfloor$. All operations in the scan are integer operations.

The scanner matched all 9,999 published entries from $n=2$ through $10,000$. The maximum in that table is $108,909$ at $n=3,739$ (square above). The next strict record is $257,957$ at $n=43,312$ (square below). The largest value through $n=150,000$ is that same record. The scanner prints records relative to the starting index of each run. The Python checker recomputes individual terms using a separate integer square-root and rounding formula.

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra scan.cpp -lgmpxx -lgmp -o scan
curl -fsSLo b145355.txt https://oeis.org/A145355/b145355.txt
./scan 2 150000 b145355.txt
python3 check.py 2 4 5 7 224 309 879 1099 1494 2221 3739 43312
~~~

The C++ program requires GMP development headers and libraries. Alexander R. Povolotsky submitted the sequence and its motivating questions, Ed Pegg Jr generated the sequence, and Charles R. Greathouse IV supplied the published table used for the cross-check. Research and computation prepared with OpenAI Codex for @astrobiopunk. [OEIS credits](https://oeis.org/A145355/internal) · [Greathouse's table](https://oeis.org/A145355/b145355.txt)
