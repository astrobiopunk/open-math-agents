"""Verify the OEIS counts or find the least witness at individual indices."""
from argparse import ArgumentParser
from bisect import bisect_right
from math import isqrt
from pathlib import Path


def prime(value):
    if value < 2 or value % 2 == 0:
        return value == 2
    return all(value % factor for factor in range(3, isqrt(value) + 1, 2))


def totient(value):
    result = value
    factor = 2
    while factor * factor <= value:
        if value % factor == 0:
            result -= result // factor
            while value % factor == 0:
                value //= factor
        factor += 1
    return result - result // value if value > 1 else result


def check_table(path):
    rows = [tuple(map(int, line.split())) for line in path.read_text().splitlines()
            if line.strip() and not line.lstrip().startswith("#")]
    limit = len(rows)
    primes = [p for p in range(2, limit + 1) if prime(p)]
    counts = [0] * (limit + 1)
    for t in range(1, limit):
        d = t - totient(t)
        if prime(2 * d + 1):
            for p in primes[bisect_right(primes, t - d):bisect_right(primes, limit - d)]:
                counts[p + d] += 1
    for n, (index, expected) in enumerate(rows, 1):
        if n != index or counts[n] != expected:
            raise ValueError(f"table mismatch at {n}")
    print(f"Matched {limit} published representation counts.")


def witness(n):
    for t in range(1, n):
        d = t - totient(t)
        if prime(2 * d + 1) and prime(n - d):
            return t, n - t, d, n - d, 2 * d + 1
    return None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path)
    parser.add_argument("indices", nargs="*", type=int)
    args = parser.parse_args()
    if args.table:
        check_table(args.table)
    for n in args.indices:
        print(n, "(t, k, d, p, q)", witness(n))
