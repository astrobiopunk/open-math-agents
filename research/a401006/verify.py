"""Certified iteration for Derek Steinkamp's A401006. Requires python-flint."""
import argparse
from collections import Counter
from functools import lru_cache
from math import prod
from pathlib import Path

from flint import fmpz


def certified_factors(n):
    factors = sorted((int(p), e) for p, e in fmpz(n).factor())
    if prod(p**e for p, e in factors) != n or any(
        e < 1 or not fmpz(p).is_prime() for p, e in factors
    ):
        raise ArithmeticError(f"invalid factorization of {n}")
    return factors


@lru_cache(maxsize=500000)
def step(n):
    if n < 2 or fmpz(n).is_prime():
        return n
    p = certified_factors(n)[-1][0]
    return n // p * 10 ** len(str(p)) + p


def trace(start, steps):
    n = start
    for i in range(steps + 1):
        if fmpz(n).is_prime():
            print(i, n, "prime", flush=True)
            return
        if i == steps:
            print(i, n, "composite", flush=True)
            return
        factors = certified_factors(n)
        print(i, n, " ".join(f"{p}^{e}" for p, e in factors), flush=True)
        n = int(str(n // factors[-1][0]) + str(factors[-1][0]))


def replay(path, start):
    """Check each supplied factorization and derive the next value arithmetically."""
    rows = Path(path).read_text().splitlines()
    if not rows:
        raise ValueError("empty trace")
    n = start
    for i, line in enumerate(rows):
        index, number, *entries = line.split()
        if int(index) != i or int(number) != n:
            raise ValueError(f"incorrect trajectory at step {i}")
        if i == len(rows) - 1:
            expected = "prime" if fmpz(n).is_prime() else "composite"
            if entries != [expected]:
                raise ValueError("incorrect final primality classification")
            print(f"verified {i} transitions from {start}; step {i} is {expected}")
            return
        factors = [tuple(map(int, entry.split("^"))) for entry in entries]
        if (not factors or any(e < 1 or not fmpz(p).is_prime() for p, e in factors)
                or prod(p**e for p, e in factors) != n):
            raise ValueError(f"incorrect factorization at step {i}")
        p = max(p for p, _ in factors)
        if p == n:
            raise ValueError("prime presented as an intermediate composite")
        n = (n // p) * 10**len(str(p)) + p


def reference(path):
    if path is None:
        return {}
    rows = (line.split("#", 1)[0].strip() for line in Path(path).read_text().splitlines())
    return dict(tuple(map(int, line.split())) for line in rows if line)


def scan(limit, steps, one_step, endpoints):
    known_steps, known_ends = reference(one_step), reference(endpoints)
    for n, expected in known_steps.items():
        if step(n) != expected:
            raise AssertionError(f"one-step mismatch at {n}")
    resolved = {}
    histogram = Counter()
    compared = 0
    for start in range(2, limit + 1):
        n, path = start, []
        while n not in resolved and len(path) < steps:
            successor = step(n)
            if successor == n:
                resolved[n] = (0, n)
                break
            path.append(n)
            n = successor
        if n not in resolved and fmpz(n).is_prime():
            resolved[n] = (0, n)
        if n not in resolved:
            histogram[None] += 1
            continue
        distance, endpoint = resolved[n]
        for prior in reversed(path):
            distance += 1
            resolved[prior] = (distance, endpoint)
        if start in known_ends:
            if endpoint != known_ends[start]:
                raise AssertionError(f"endpoint mismatch at {start}")
            compared += 1
        histogram[distance if distance <= steps else None] += 1
    total = 0
    for h in range(steps + 1):
        total += histogram[h]
        print(h, histogram[h], total)
    print(f"{histogram[None]} of {limit - 1} starts had no prime through step {steps}")
    print(f"matched {len(known_steps)} published one-step values and {compared} published endpoints")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["scan", "trace", "replay"])
    parser.add_argument("number", type=int, help="inclusive scan limit or trajectory start")
    parser.add_argument("steps", type=int, nargs="?", default=30)
    parser.add_argument("--file", help="factor trace for replay")
    parser.add_argument("--one-step", help="OEIS A401006 b-file")
    parser.add_argument("--endpoints", help="OEIS A397122 b-file")
    args = parser.parse_args()
    if args.number < 2 or args.steps < 0:
        parser.error("use a start or limit >= 2 and a nonnegative step count")
    if args.mode == "scan":
        scan(args.number, args.steps, args.one_step, args.endpoints)
    elif args.mode == "trace":
        trace(args.number, args.steps)
    elif args.file:
        replay(args.file, args.number)
    else:
        parser.error("replay requires --file")
