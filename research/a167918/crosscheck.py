"""Independent checks for the million-row table produced by verify.cpp."""
import sys
from itertools import islice
from math import isqrt
from pathlib import Path


def primes_up_to(limit):
    prime = bytearray(b"\1") * (limit + 1)
    prime[0:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p::p] = bytes((limit - p * p) // p + 1)
    return [i for i, flag in enumerate(prime) if flag]


def prime_count(x):
    # Count unsieved integers >=2 up to each distinct floor(x/i).
    # After sieving through sqrt(x), only primes remain in the count.
    root = isqrt(x)
    bounds = sorted(set(range(1, root + 1)) | {x // i for i in range(1, root + 1)},
                    reverse=True)
    counts = {v: v - 1 for v in bounds}
    for p in range(2, root + 1):
        before = counts[p - 1]
        if counts[p] == before:
            continue
        square = p * p
        for v in bounds:
            if v < square:
                break
            counts[v] -= counts[v // p] - before
    return counts[x]


def is_prime(x, divisors):
    for p in divisors:
        if p * p > x:
            break
        if x % p == 0:
            return x == p
    return x >= 2


def main(table, oeis):
    prefix = []
    largest_index = largest_ratio = (0, 0, 0)
    size = 0
    with Path(table).open() as rows:
        for size, line in enumerate(rows, 1):
            n, k, t = map(int, line.split())
            assert n == size and k > n and t >= 2
            if n <= 1000:
                prefix.append((n, k, t))
            if k > largest_index[1]:
                largest_index = (n, k, t)
            if t > largest_ratio[2]:
                largest_ratio = (n, k, t)
    assert size == 1_000_000
    published = [tuple(map(int, line.split())) for line in Path(oeis).read_text().splitlines()
                 if line.strip() and not line.startswith("#")]
    assert len(published) >= 62
    assert all(prefix[n - 1][:2] == (n, k) for n, k in published if n <= len(prefix))

    primes = primes_up_to(17_000_000)
    sums = [p + q for p, q in zip(primes, islice(primes, 1, None))]
    for n, k, t in prefix:
        divisor = sums[n - 1]
        # Direct scan in increasing index, with no midpoint table.
        first = next(j for j in range(n, k) if sums[j] % divisor == 0)
        assert (first + 1, sums[first] // divisor) == (k, t)
    print("OEIS prefix checked. Direct search matched the first 1000 least witnesses.")

    for n, k, ratio in sorted({largest_index, largest_ratio}):
        d = sums[n - 1]
        assert d % 2 == 0
        m = d // 2
        final_center = ratio * m
        divisors = primes_up_to(isqrt(2 * final_center) + 1)
        for t in range(2, ratio + 1):
            center = t * m
            lo = center
            while not is_prime(lo, divisors):
                lo -= 1
            hi = center
            while not is_prime(hi, divisors):
                hi += 1
            assert (lo < hi and lo + hi == 2 * center) == (t == ratio)
        assert prime_count(lo) == k
        print(f"n={n}, start={primes[n-1]},{primes[n]}, k={k}, end={lo},{hi}, ratio={ratio}")


if __name__ == "__main__":
    main(*sys.argv[1:])
