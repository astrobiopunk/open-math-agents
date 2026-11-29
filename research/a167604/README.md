# Prime coverage in Kok Seng Chua's sequence

Chua asks whether every prime appears when each term is the least prime dividing some $d+N/d$, where $N$ is the product of earlier terms and $d$ divides $N$. A direct computation matched Max Alekseyev's 2,500 published terms. Through term 3,050 every prime below 27,941 occurs. The conjecture for all primes remains open. [OEIS entry](https://oeis.org/A167604) · [Published table](https://oeis.org/A167604/b167604.txt)

| Index | Term | Least prime still missing |
|---:|---:|---:|
| 2,500 | 22,343 | 22,307 |
| 3,000 | 27,481 | 27,427 |
| 3,003 | 27,427 | 27,479 |
| 3,050 | 27,967 | 27,941 |

For each unused prime $p$, a divisor $d$ is invertible modulo $p$. Consequently $p$ divides $d+N/d$ precisely when $d^2=-N\pmod p$. The checker discards quadratic nonresidues by Euler's criterion. For the remaining candidates it tests whether a square root occurs among the actual divisor residues. Starting with $S=\{1\}$, it updates $S$ to $S\cup tS$ for each earlier term $t$. Induction shows that this enumerates exactly the residues of products of subsets of those terms. The terms stay distinct because each earlier prime divides exactly one of the two summands in $d+N/d$. Taking the first eligible unused prime therefore recovers Chua's minimum.

Run the following in this directory with Python 3.

~~~sh
curl -fsSLo b167604.txt https://oeis.org/A167604/b167604.txt
python3 check.py b167604.txt
~~~

Kok Seng Chua introduced the sequence, Max Alekseyev extended it and supplied the table, and Peter Munn explained the empty-product initialization. Andrew R. Booker proved a coverage theorem for a variant that permits choosing which eligible prime comes next. His paper distinguishes that theorem from Chua's least-prime rule. Computation prepared with OpenAI Codex for @astrobiopunk. [OEIS credits](https://oeis.org/A167604/internal) · [Booker's paper](https://arxiv.org/abs/1605.08929)
