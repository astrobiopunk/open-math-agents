"""Verify the composite bands and the positive terms using Python 3."""

from itertools import product
from math import gcd, isqrt, lcm


def smallest_divisor(value):
    return next((d for d in range(2, isqrt(value) + 1) if value % d == 0), value)


def exponent_period(p):
    residue = 3 % p
    order = 1
    while residue != 1:
        residue = 3 * residue % p
        order += 1
    return order


def verify_bands():
    # (slope numerator, slope denominator, offset); k = floor(n*a/b) + j.
    tracks = ([(0, 1, k) for k in range(3)]
              + [(1, 1, -d) for d in range(1, 4)]
              + [(1, 2, j) for j in (-1, 0, 1)])
    orders_period = 1
    records = []
    for seed in (4, 5):
        for a, b, j in tracks:
            k = seed * a // b + j
            for s, c in product((-1, 1), repeat=2):
                value = 3**seed + s * 3**k + c
                divisor = smallest_divisor(value)
                if divisor == 3:
                    assert a == 0 and k == 0 and s + c == 0
                else:
                    orders_period = lcm(orders_period, exponent_period(divisor))
                records.append((seed, a, b, j, s, c, divisor))
    period = lcm(*(b for _, b, _ in tracks)) * orders_period
    assert period == 23_278_797_153_612_000

    for seed, a, b, j, s, c, divisor in records:
        assert (a * period) % b == 0
        k_step = a * period // b
        if divisor != 3:
            assert pow(3, period, divisor) == pow(3, k_step, divisor) == 1
        for t in (1, 2):
            n = seed + t * period
            k = n * a // b + j
            assert 0 <= k < n
            assert (pow(3, n, divisor) + s * pow(3, k, divisor) + c) % divisor == 0
            # All candidates at n >= seed+1 exceed even the largest seed value.
            assert 1 < divisor < 2 * 3**seed - 1
    print(f"Verified {len(records)} track certificates for n = 4, 5 modulo {period}, after the seed block")


# (n, k, sign on 3**k, Pocklington base). The constant term is +1.
WITNESSES = (
    (7400, 7128, -1, 2), (7401, 6413, 1, 2), (7402, 5940, -1, 3),
    (7499, 5820, -1, 2), (7621, 6793, -1, 2), (9659, 6920, -1, 2),
    (11359, 9167, -1, 2),
)


def verify_primes():
    for n, k, sign, base in WITNESSES:
        assert 0 < k < n and sign in (-1, 1)
        power = 3**k
        candidate = 3**n + sign * power + 1
        assert (candidate - 1) % power == 0 and power**2 > candidate
        residue = pow(base, (candidate - 1) // 3, candidate)
        assert pow(residue, 3, candidate) == 1 and gcd(residue - 1, candidate) == 1
        operator = "+" if sign == 1 else "-"
        print(f"a({n}) >= 1: 3^{n} {operator} 3^{k} + 1 is prime")


if __name__ == "__main__":
    verify_bands()
    verify_primes()
