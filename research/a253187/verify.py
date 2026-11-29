"""Verify the six sign-restricted sums up to an inclusive limit."""
import argparse
from itertools import count
from math import isqrt

PAIRS = ((5, 7), (5, 9), (5, 13), (6, 5), (6, 7), (7, 5))


def polygon(s, i):
    return ((s - 2) * i * i - (s - 4) * i) // 2


def values(s, sign, limit):
    for i in count():
        value = polygon(s, sign * i)
        if value > limit:
            return
        yield value


def two_summands(k, limit, mask):
    # Bit i is set exactly when the second summand can equal i.
    packed = bytearray(limit // 8 + 1)
    for value in values(k, -1, limit):
        packed[value // 8] |= 1 << (value % 8)
    second = int.from_bytes(packed, 'little')
    pair = 0
    for first in values(k, 1, limit):
        pair |= (second << first) & mask
    return pair


def direct(k, m, limit):
    # Independent enumeration using P_s(i) = i + (s-2)*binom(i,2).
    def branch(s, sign):
        result = set()
        for i in count():
            j = sign * i
            value = j + (s - 2) * (j * (j - 1) // 2)
            if value > limit:
                return result
            result.add(value)

    pair = {x + y for x in branch(k, 1) for y in branch(k, -1) if x + y <= limit}
    third = branch(m, 1) | branch(m, -1)
    return {s + z for s in pair for z in third if s + z <= limit}


def least_witness(k, m, n, max_radius):
    # Invert P_k(-y) = r via the discriminant, independently of the bitset.
    a, c = k - 2, k - 4
    for radius in range(max_radius + 1):
        for z in ([0] if radius == 0 else [radius, -radius]):
            remainder = n - polygon(m, z)
            for x, px in enumerate(values(k, 1, remainder)):
                root = isqrt(c * c + 8 * a * (remainder - px))
                y = (root - c) // (2 * a)
                if px + polygon(k, -y) == remainder:
                    return x, y, z
    raise AssertionError(f"no witness at n={n}")


def verify(limit):
    mask = (1 << (limit + 1)) - 1
    small = min(1000, limit)
    previous_k = None
    for k, m in PAIRS:
        if k != previous_k:
            pair = two_summands(k, limit, mask)
            previous_k = k
        missing = mask
        for radius in count():
            lower = polygon(m, radius)
            upper = polygon(m, -radius)
            if lower > limit:
                raise ValueError(f"pair {(k, m)} misses n={(missing & -missing).bit_length()-1}")
            before = missing
            missing &= ~(pair << lower)
            if radius and upper <= limit:
                missing &= ~(pair << upper)
            if not missing:
                hardest = (before & -before).bit_length() - 1
                break
        if len(direct(k, m, small)) != small + 1:
            raise AssertionError(f"independent enumeration failed for {(k, m)}")
        witness = least_witness(k, m, hardest, radius)
        if abs(witness[2]) != radius:
            raise AssertionError(f"independent least radius mismatch at n={hardest}")
        print(f"({k},{m}): covered 0..{limit}; max least |z|={radius}; first at n={hardest}, witness={witness}",
              flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('limit', type=int, nargs='?', default=10_000_000)
    args = parser.parse_args()
    if args.limit < 0:
        parser.error("limit must be nonnegative")
    verify(args.limit)
