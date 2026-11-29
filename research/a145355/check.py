"""Independent exact checks of A145355 at specified indices."""
from argparse import ArgumentParser
from math import factorial, isqrt


def term(n):
    f = factorial(n)
    r = (isqrt(4 * f) + 1) // 2
    offset = r * r - f
    q, remainder = divmod(r, abs(offset))
    return q + (2 * remainder >= abs(offset)), offset > 0


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("indices", type=int, nargs="+")
    args = parser.parse_args()
    for n in args.indices:
        if n < 2:
            parser.error("indices must be at least 2")
        a, above = term(n)
        print(n, a, "square above" if above else "square below")
