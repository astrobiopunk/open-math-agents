"""Check the square-class rank using integer numerators and Euler's criterion."""
from math import isqrt
import argparse


def primes(start, stop):
    flags = bytearray([1]) * (stop - start)
    for p in range(2, isqrt(stop) + 1):
        first = max(p * p, ((start + p - 1) // p) * p)
        if first < stop:
            flags[first-start::p] = bytes(1 + (stop - 1 - first) // p)
    return (start + i for i, flag in enumerate(flags) if flag)


def character_row(q, depth):
    # Column order here is by innermost sign within each level.
    values = [4 * s - 1 for s in (1, -1)]
    denominator = 4
    bits = []
    for level in range(1, depth + 1):
        for i, inner in enumerate((1, -1)):
            numerator = values[i]
            d = -numerator if level == 1 else numerator
            char = pow(d, (q - 1) // 2, q)
            if char == 0:
                return None
            bits.append('1' if char == q - 1 else '0')
            outer = -inner if level % 2 else inner
            values[i] = (numerator**2 + outer * denominator * (numerator + denominator)) % q
        denominator = denominator**2 % q
    return int(''.join(bits), 2)


def check(depth):
    basis = {}
    count = 0
    for q in primes(10_000_000, 10_300_000):
        count += 1
        row = character_row(q, depth)
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
        if len(basis) == 2 * depth:
            print(f'depth={depth} rank={len(basis)} tested={count} last_prime={q}')
            return
    raise ValueError('sample exhausted before reaching full rank')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('depth', type=int, nargs='?', default=64)
    args = parser.parse_args()
    if not 1 <= args.depth <= 4096:
        parser.error('supported depth is 1 through 4096')
    check(args.depth)
