"""Reproduce the Chua sequence calculation and cross-check an OEIS b-file."""
from argparse import ArgumentParser
from heapq import heapify, heappop, heappush
from math import isqrt
from pathlib import Path


def primes_through(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p::p] = bytes((limit - p * p) // p + 1)
    return [p for p, value in enumerate(prime) if value]


def eligible(prime, product, terms):
    target = -product % prime
    if prime > 2 and pow(target, (prime - 1) // 2, prime) != 1:
        return False
    residues = {1}
    if target == 1:
        return True
    for term in reversed(terms):
        added = {term * r % prime for r in residues} - residues
        if any(r * r % prime == target for r in added):
            return True
        residues.update(added)
    return False


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path, help="OEIS b167604.txt")
    parser.add_argument("--terms", type=int, default=3050)
    parser.add_argument("--prime-limit", type=int, default=40000)
    args = parser.parse_args()
    if args.terms < 1 or args.prime_limit < 2:
        parser.error("provide a positive term count and a prime limit of at least two")
    reference = {}
    for line in args.table.read_text().splitlines():
        fields = line.partition("#")[0].split()
        if fields:
            index, value = map(int, fields)
            reference[index] = value
    unused = primes_through(args.prime_limit)
    heapify(unused)
    terms = []
    product = 1
    checked = 0
    for index in range(1, args.terms + 1):
        skipped = []
        while unused:
            p = heappop(unused)
            if eligible(p, product, terms):
                break
            skipped.append(p)
        else:
            parser.error(f"increase --prime-limit for term {index}")
        for q in skipped:
            heappush(unused, q)
        if index in reference:
            checked += 1
            if p != reference[index]:
                raise ValueError(f"term {index}: computed {p}, table gives {reference[index]}")
        terms.append(p)
        product *= p
        if index in (2500, 3000, 3003, args.terms):
            missing = unused[0] if unused else f"> {args.prime_limit}"
            print(f"term {index} = {p}, least missing prime {missing}")
    print(f"matched {checked} table entries")


if __name__ == "__main__":
    main()
