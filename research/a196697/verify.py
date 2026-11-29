"""Verify prime witnesses for positive terms of OEIS A196697 with Python 3."""

# (sequence index n, exponent k, sign on 2**k, Proth witness)
CERTIFICATES = (
    (10001, 9594, 1, 5),
    (10002, 7506, -1, 11),
    (10003, 8164, -1, 3),
)


def verify(n, k, sign, base):
    if not (0 < k < n and sign in (-1, 1)):
        raise ValueError("invalid candidate")
    coefficient = (1 << (n - k)) + sign
    if not (coefficient % 2 == 1 and 0 < coefficient < (1 << k)):
        raise ValueError("candidate is outside Proth's criterion")
    candidate = (1 << n) + sign * (1 << k) + 1
    if pow(base, (candidate - 1) // 2, candidate) != candidate - 1:
        raise ValueError(f"failed primality certificate for n={n}")


if __name__ == "__main__":
    for index, exponent, sign, base in CERTIFICATES:
        verify(index, exponent, sign, base)
        operator = "+" if sign == 1 else "-"
        print(f"a({index}) >= 1: 2^{index} {operator} 2^{exponent} + 1 is prime")
