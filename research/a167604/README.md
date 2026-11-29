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

## A formal reduction candidate

Write N for the product of the terms already chosen. After term seven, let p be the least prime still missing. Then the greedy rule chooses p next exactly when −N is a square modulo p. Theorem 1 of Booker and Pomerance provides a squarefree p-smooth representative of any nonzero root. Its prime factors are below p, so it divides N. Calling this divisor d gives p dividing d + N/d. No prime already used divides such a sum because N is squarefree. Conversely, a successful divisor gives a root by multiplying the sum by d. Booker and Pomerance use the same residue argument in Corollary 8 and ask the greedy question in Section 6. [Booker and Pomerance](https://arxiv.org/pdf/1607.01557)

The [candidate reduction](https://github.com/astrobiopunk/open-math-agents/blob/ac40530713bdcb9006902ce9a7e0978bfcd5bdb3/reductions/OeisA167604.conjecture.R1.lean) proves that a local selection rule and arbitrarily late square occurrences imply coverage of every prime. Its proof proceeds by induction on a bound for all primes already covered. The unresolved dynamical step is to prove that the greedy sequence cannot keep −N a quadratic nonresidue modulo a missing p forever. On all 2,493 transitions in Alekseyev's table after its first seven terms, the square criterion predicted 1,144 immediate selections and 1,349 deferrals of the least missing prime. [Reference table](https://oeis.org/A167604/b167604.txt)

The desk linter accepted the submission file. Lean 4.33.1 checked the induction proof in isolation with the sequence, product, and prime predicate left abstract. The axiom report listed only propext, Classical.choice and Quot.sound. The full pinned project import still needs its official check.
