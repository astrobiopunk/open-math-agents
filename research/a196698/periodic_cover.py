"""Exactly count residue classes covered by small primes for OEIS A196698."""

from itertools import product
from math import gcd, isqrt, prod

BASE = 5040
PRIME_LIMIT = 500_000
LIFT_LIMIT = 421
# n has this residue modulo BASE times the selected pairwise coprime lifts.
RESIDUE = int(
    "464693072890468999995190620421706902390434698217006119433363332526270334528355368785565"
    "09814302873331726369379475896211045602444635280042520712347375556880033339776638848779"
)
SIGNS = tuple(product((-1, 1), repeat=2))
SET_BIT = tuple(bytes(mask | (1 << bit) for mask in range(256))
                for bit in range(4))


def primes_up_to(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes(1 + (limit - p*p) // p)
    return [p for p, is_prime in enumerate(sieve) if is_prime]


def prime_factors(n):
    divisor = 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            yield divisor
            while n % divisor == 0:
                n //= divisor
        divisor += 1
    if n > 1:
        yield n


def order_of_three(p):
    order = p - 1
    for q in prime_factors(p - 1):
        while order % q == 0 and pow(3, order // q, p) == 1:
            order //= q
    return order


def mark_hits(masks, p, order, residue):
    top = pow(3, residue % order, p)
    # 3^n + s*3^k + c = 0 modulo p exactly at 3^k = -s*(3^n+c).
    wanted = {}
    for bit, (sign, constant) in enumerate(SIGNS):
        target = (-sign * (top + constant)) % p
        wanted.setdefault(target, []).append(bit)
    power = 1
    for k in range(order):
        for bit in wanted.get(power, ()):
            masks[k::order] = masks[k::order].translate(SET_BIT[bit])
        power = 3 * power % p


def count_cover(base, residue, primes, lifts):
    # Every prime in group q has a test depending only on k modulo base*q.
    groups = {q: [] for q in (1, *lifts)}
    for p in primes:
        if p <= 3:
            continue
        order = order_of_three(p)
        q = order // gcd(order, base)
        if q in groups:
            groups[q].append((p, order))

    # For each base class and subset of signs, count lifts on which every
    # sign in that subset is still undivided by the groups processed so far.
    survivors = [[1] * 16 for _ in range(base)]
    compatible_masks = [[m for m in range(16) if not (m & subset)] for subset in range(16)]
    for q, factors in groups.items():
        masks = bytearray(base * q)
        for p, order in factors:
            mark_hits(masks, p, order, residue)
        for b in range(base):
            row = masks[b::base]
            counts = [row.count(m) for m in range(16)]
            for subset, compatible in enumerate(compatible_masks):
                survivors[b][subset] *= sum(counts[m] for m in compatible)

    period = base * prod(lifts)
    totals = [sum(row[subset] for row in survivors) for subset in range(16)]
    assert totals[0] == period
    all_four_hit = sum((-1)**subset.bit_count() * v for subset, v in enumerate(totals))
    signed_survivors = sum(totals[1 << bit] for bit in range(4))
    return period, all_four_hit, signed_survivors


def check_small_example():
    # Direct enumeration independently checks the grouping and inclusion-exclusion.
    base, residue, lifts = 12, 19, [5, 7]
    period = base * prod(lifts)
    primes = primes_up_to(200)
    eligible = [p for p in primes if p > 3
                and any(pow(3, base*q, p) == 1 for q in [1, *lifts])]
    all_hit = left = 0
    for k in range(period):
        hits = [any((pow(3, residue, p) + sign * pow(3, k, p) + c) % p == 0
                    for p in eligible) for sign, c in SIGNS]
        all_hit += all(hits)
        left += hits.count(False)
    assert count_cover(base, residue, primes, lifts) == (period, all_hit, left)


if __name__ == "__main__":
    check_small_example()
    lifts = [q for q in primes_up_to(LIFT_LIMIT) if BASE % q]
    period, covered, left = count_cover(BASE, RESIDUE, primes_up_to(PRIME_LIMIT), lifts)
    assert 0 < RESIDUE < period
    assert 1000 * covered > 533 * period
    assert 1000 * left < 568 * period
    print(f"Period: {period}\nAll four signs composite: {covered}\nSurviving signed candidates: {left}")
