"""Check the examples, the low-order frontier, and the five known factorizations."""

from math import isqrt, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def q_free(e, q):
    while e % q == 0:
        e //= q
    return e


def verify_frontier():
    primes = [p for p in range(3, 2001, 2) if prime(p)]
    pairs = 0
    low_hits = set()
    for q in primes:
        for p in primes:
            if (p + 1) % q:
                continue
            pairs += 1
            for u in (1, 2, 3):
                if pow(q, u, p) == p - 1:
                    low_hits.add((q, p, u))
            for e in (q, 2 * q, 3 * q, q**2, 2 * q**2, 4 * q**3):
                direct = pow(q, e, p) == p - 1
                assert direct == (pow(q, q_free(e, q), p) == p - 1)
    assert low_hits == {(3, 5, 2)}
    assert prime(67) and prime(937) and 938 % 67 == 0 and pow(67, 4, 937) == 936
    print(f"{pairs} donor pairs checked; low exception (3, 5), order-eight example (67, 937)")


def verify_layers():
    for q, u, t in ((3, 1, 3), (3, 2, 2), (5, 1, 1), (7, 1, 1)):
        x = q**u
        distinct = set()
        for j in range(1, t + 1):
            y = x ** (q ** (j - 1))
            layer, remainder = divmod(y**q + 1, y + 1)
            assert remainder == 0 and layer > 1
            r = next((d for d in range(2, isqrt(layer) + 1) if layer % d == 0), layer)
            order = 2 * q**j
            assert prime(r) and (r - 1) % order == 0
            assert pow(x, order, r) == 1
            assert all(pow(x, order // d, r) != 1 for d in (2, q))
            assert pow(x, q**t, r) == r - 1 and r not in distinct
            distinct.add(r)
        print(f"q={q}, u={u}, t={t}: forced primes {sorted(distinct)}")


def verify_known_numbers():
    wall = {2: 18, 3: 1, 5: 4, 7: 1, 11: 1, 13: 1, 19: 1, 37: 1,
            79: 1, 109: 1, 157: 1, 313: 1}
    factorizations = [
        {2: 1, 3: 1}, {2: 2, 3: 1, 5: 1}, {2: 1, 3: 2, 5: 1},
        {2: 6, 3: 1, 5: 1, 7: 1, 13: 1}, wall,
    ]
    for factors in factorizations:
        assert all(prime(p) for p in factors)
        n = prod(p**e for p, e in factors.items())
        components = {p: p**e + 1 for p, e in factors.items()}
        assert prod(components.values()) == 2 * n
        for q, e in factors.items():
            if q == 2 or e == 1:
                continue
            donors = [p for p, ep in factors.items() if p != 2 and ep == 1 and (p + 1) % q == 0]
            sources = {p: [r for r, value in components.items() if value % p == 0] for p in donors}
            assert all(len(origins) == 1 for origins in sources.values())
            t = 0
            while e % q == 0:
                e //= q
                t += 1
            assert len(donors) + t <= factors[2]
            if factors == wall:
                assert sources == {19: [37], 79: [157], 109: [2]}
            print(f"n={n}, q={q}, donor sources={sources}")


if __name__ == "__main__":
    verify_frontier()
    verify_layers()
    verify_known_numbers()
