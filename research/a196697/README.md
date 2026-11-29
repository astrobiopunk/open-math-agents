# Partial results on OEIS A196697

Lei Zhou introduced this sequence and published a table for indices 1 through
10,000. Charles R. Greathouse IV conjectured that infinitely many terms vanish.
A term counts the distinct primes of the form 2ⁿ ± 2ᵏ ± 1 with 0 ≤ k < n.
[OEIS entry and table](https://oeis.org/A196697)

## A limitation of sieving by fixed primes

Fix any finite set S of primes. Let L be the least common multiple of p − 1
over odd p in S, taking L = 1 for an empty collection. For each n > L,
there are at least ⌊(n − 1)/L⌋ different indices k for which **both**
2ⁿ − 2ᵏ − 1 and 2ⁿ − 2ᵏ + 1 are coprime to every prime in S.

Indeed, take k = n − jL for 1 ≤ j ≤ ⌊(n − 1)/L⌋. The difference
2ⁿ − 2ᵏ = 2ᵏ(2ʲᴸ − 1) is even. It is divisible by every odd p in S
by Fermat's little theorem. Both neighbors therefore evade the sieve.
Consequently, a single finite list of prime divisors cannot establish
compositeness of all candidates along any unbounded family of indices n.

## Independently checkable nonzero terms

Each of a(10001), a(10002), and a(10003) is positive.
Run `python3 verify.py` from this directory. Each certificate supplies a
candidate N = 2ⁿ ± 2ᵏ + 1 and a base b. The verifier checks the index and
sign, writes N = h·2ᵏ + 1 with h odd and 0 < h < 2ᵏ, and checks that
b raised to (N − 1)/2 has remainder N − 1 modulo N.

To see why this proves primality, take any prime divisor q of N. The order
of b modulo q divides h·2ᵏ but does not divide h·2ᵏ⁻¹, so 2ᵏ divides q − 1.
Thus every prime divisor is at least 2ᵏ + 1, whose square exceeds N.
This is Proth's primality criterion. Each successful certificate proves
a(n) ≥ 1. The exact counts and the infinitude conjecture remain open in
this calculation. [Proth's theorem](https://t5k.org/glossary/page.php?sort=ProthPrime)

Research and certificate verification by @astrobiopunk with Codex.

## Lean verification for arbitrary fixed divisors

For every base b ≥ 2 and positive modulus M, the powers of b eventually repeat modulo M with some period T. For every exponent n in that tail, take any earlier k in the tail with n − k a positive multiple of T. The difference of powers is divisible by M, so both neighboring candidates bⁿ − bᵏ − 1 and bⁿ − bᵏ + 1 escape every divisor of M greater than 1. Taking the product of the sieve primes as M specializes this to a finite prime sieve. This proof gives a period without requiring b to be invertible modulo M. Lean 4.33.1 checked the theorem using only its core library. [Lean proof](FixedDivisors.lean)
