// Sieve the indices k by the two possible roots of 3*k*(k+1)+1 modulo p.
#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string_view>
#include <vector>

using U64 = std::uint64_t;

U64 value(U64 k) { return 3 * k * (k + 1) + 1; }

U64 power_mod(U64 base, U64 exponent, U64 p) {
    U64 out = 1;
    while (exponent) {
        if (exponent & 1) out = out * base % p;
        base = base * base % p;
        exponent >>= 1;
    }
    return out;
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: scan LAST b002407.txt\n";
        return 2;
    }
    U64 last;
    const std::string_view arg(argv[1]);
    auto parsed = std::from_chars(arg.data(), arg.data() + arg.size(), last);
    if (parsed.ec != std::errc{} || parsed.ptr != arg.data() + arg.size() ||
        last < 1 || last > 100000000) return 2;
    U64 limit = static_cast<U64>(std::sqrt(static_cast<double>(value(last))));
    while ((limit + 1) * (limit + 1) <= value(last)) ++limit;
    while (limit * limit > value(last)) --limit;
    std::vector<bool> prime(limit + 1, true), keep(last + 1, true);
    for (U64 p = 2; p * p <= limit; ++p)
        if (prime[p])
            for (U64 j = p * p; j <= limit; j += p) prime[j] = false;

    for (U64 p = 7; p <= limit; p += 6) {
        if (!prime[p]) continue;
        U64 omega = 1;
        for (U64 a = 2; omega == 1; ++a)
            omega = power_mod(a, (p - 1) / 3, p);
        U64 root = ((2 * p - omega - 2) % p) * ((2 * p + 1) / 3) % p;
        for (U64 r : {root, p - 1 - root}) {
            U64 first = value(r) == p ? r + p : r;
            for (U64 j = first; j <= last; j += p) keep[j] = false;
        }
    }
    std::ifstream table(argv[2]);
    if (!table) return 2;
    U64 count = 0, previous = 0, gap = 0, left = 0, pairs = 0, triples = 0;
    for (U64 k = 1; k <= last; ++k) {
        if (!keep[k]) continue;
        ++count;
        if (count <= 10000) {
            U64 index, expected;
            if (!(table >> index >> expected) || index != count || expected != value(k))
                return 1;
        }
        if (previous && k - previous > gap) {
            gap = k - previous;
            left = previous;
        }
        if (k > 1 && keep[k-1]) {
            ++pairs;
            if (k > 2 && keep[k-2]) ++triples;
        }
        previous = k;
    }
    std::cout << "k through " << last << ", primes " << count << ", checked table rows "
              << std::min<U64>(10000,count) << ", adjacent pairs " << pairs
              << ", consecutive triples " << triples << ", largest index gap "
              << gap << " from " << left << " to " << left + gap << '\n';
}
