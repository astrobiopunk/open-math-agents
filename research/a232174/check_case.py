"""List all prime-pair representations at a given index using trial division."""
from argparse import ArgumentParser
from math import isqrt


def prime(value):
    return value >= 2 and all(value % d for d in range(2, isqrt(value) + 1))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("index", type=int)
    args = parser.parse_args()
    for y in range(1, args.index):
        x = args.index - y
        linear = x + args.index * y
        quadratic = x * x + args.index * y * y
        if prime(linear) and prime(quadratic):
            print(x, y, linear, quadratic)
