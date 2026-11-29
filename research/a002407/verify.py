"""Verify the Cuban prime and a proper divisor for each neighboring polynomial value."""
import json
from math import isqrt
from pathlib import Path


def f(k):
    return 3 * k * (k + 1) + 1


def verify_prime(n, exponent, base):
    modulus = 1 << exponent
    if (n - 1) % modulus or not (1 < n < modulus**3):
        raise ValueError("factor or size condition failed")
    if pow(base, (n - 1) // 2, n) != n - 1:
        raise ValueError("modular order condition failed")
    # If n is composite, n=(1+modulus*u)*(1+modulus*v).
    quotient = (n - 1) // modulus
    pair_sum = 1 + (quotient - 1) % modulus
    pair_product = (quotient - pair_sum) // modulus
    discriminant = pair_sum**2 - 4 * pair_product
    if discriminant >= 0 and isqrt(discriminant)**2 == discriminant:
        raise ValueError("the discriminant does not exclude a factorization")


def verify_neighbors(k, radius, bound):
    if k <= radius or f(k - radius) <= bound:
        raise ValueError("index or proper-divisor condition failed")
    factors = {}
    for p in range(7, bound + 1, 6):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        centre = k % p
        for root in range(p):
            if f(root) % p:
                continue
            start = -radius + (root - centre + radius) % p
            for offset in range(start, radius + 1, p):
                factors.setdefault(offset, p)
    if set(factors) != set(range(-radius, radius + 1)) - {0}:
        raise ValueError("the neighboring indices were not covered exactly")
    if any(f((k + h) % p) % p for h, p in factors.items()):
        raise ValueError("a neighbor's factor failed direct verification")
    return factors


if __name__ == "__main__":
    certificate = json.loads(Path(__file__).with_name("certificate.json").read_text())
    exponent = certificate["exponent_of_two"]
    k = int(certificate["index_multiplier_hex"], 16) << exponent
    n = f(k)
    verify_prime(n, exponent, certificate["base"])
    factors = verify_neighbors(k, certificate["radius"], certificate["divisor_bound"])
    print(f"Certified a {len(str(n))}-digit prime and {len(factors)} composite neighbors.")
    print(f"Divisors used: {len(set(factors.values()))}; largest: {max(factors.values())}.")
