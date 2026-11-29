"""Check Sun's count table, or independently find the least prime witness at one index."""
from argparse import ArgumentParser
from math import isqrt
from pathlib import Path


def is_prime(value):
    if value < 2 or value % 2 == 0:
        return value == 2
    return all(value % d for d in range(3, isqrt(value) + 1, 2))


def check_table(path):
    rows = [tuple(map(int, line.split())) for line in path.read_text().splitlines()
            if line.strip() and not line.lstrip().startswith("#")]
    last = len(rows)
    sigma = [0] * (2 * last)
    for d in range(1, len(sigma)):
        for multiple in range(d, len(sigma), d):
            sigma[multiple] += d
    cap = 4 * last
    # Bit m selects an admissible distance. Positive primes at centre-m
    # automatically impose the strict distance bound in the formal statement.
    distances = sum(1 << m for m in set(sigma[1:]) if m < 2 * last)
    primes = [p for p in range(2, cap) if is_prime(p)]
    forward = sum(1 << p for p in primes)
    backward = sum(1 << (cap - p) for p in primes)
    for n, (index, count) in enumerate(rows, 1):
        centre = 2 * n - 1
        found = distances & (forward >> centre) & (backward >> (cap - centre))
        if index != n or found.bit_count() != count:
            raise ValueError(f"count mismatch at {n}")
    print(f"Matched {last} published counts.")


def witness(n):
    for p in range(3, 2 * n - 2, 2):
        left, right = 2 * n - 2 - p, 2 * n + p
        if is_prime(p) and is_prime(left) and is_prime(right):
            return p, left, right
    return None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path)
    parser.add_argument("indices", type=int, nargs="*")
    args = parser.parse_args()
    if args.table:
        check_table(args.table)
    for n in args.indices:
        print(n, witness(n))
