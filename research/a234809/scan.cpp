// Find the least t=n-k using a segmented prime sieve and precomputed cototients.
#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string_view>
#include <vector>

using U64 = std::uint64_t;
constexpr unsigned cap = 65536;
constexpr unsigned segment_size = 1 << 20;

std::vector<bool> prime_table(unsigned limit) {
    std::vector<bool> prime(limit + 1, true);
    prime[0] = prime[1] = false;
    for (unsigned p = 2; p <= limit / p; ++p) {
        if (prime[p]) {
            for (unsigned x = p * p; x <= limit; x += p) prime[x] = false;
        }
    }
    return prime;
}

struct Candidate { unsigned t, d; };

std::vector<Candidate> candidates(const std::vector<bool>& prime) {
    std::vector<unsigned> phi(cap + 1);
    std::iota(phi.begin(), phi.end(), 0u);
    for (unsigned p = 2; p <= cap; ++p) {
        if (phi[p] == p) {
            for (unsigned t = p; t <= cap; t += p) phi[t] -= phi[t] / p;
        }
    }
    std::vector<bool> seen(cap + 1);
    std::vector<Candidate> out;
    for (unsigned t = 1; t <= cap; ++t) {
        unsigned d = t - phi[t];
        if (prime[2 * d + 1] && !seen[d]) {
            seen[d] = true;
            out.push_back({t, d});
        }
    }
    return out;
}

class PrimeSegment {
    std::vector<U64> bits;
public:
    PrimeSegment(U64 low, U64 high, const std::vector<unsigned>& primes)
        : bits((high - low) / 64 + 2, ~U64{0}) {
        for (U64 p : primes) {
            if (p * p > high) break;
            U64 start = std::max(p * p, (low + p - 1) / p * p);
            for (U64 i = start; i <= high; i += p) {
                U64 j = i - low;
                bits[j / 64] &= ~(U64{1} << (j % 64));
            }
        }
        if (low <= 1) {
            for (U64 v = low; v <= 1; ++v) bits[0] &= ~(U64{1} << (v - low));
        }
    }

    U64 window(U64 i) const {
        unsigned shift = i % 64;
        U64 word = bits[i / 64] >> shift;
        return shift ? word | (bits[i / 64 + 1] << (64 - shift)) : word;
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    U64 last;
    std::string_view arg(argv[1]);
    auto parsed = std::from_chars(arg.data(), arg.data() + arg.size(), last);
    if (parsed.ec != std::errc{} || parsed.ptr != arg.data() + arg.size()
        || last < 3 || last > 10000000000ULL) return 2;
    unsigned root = static_cast<unsigned>(std::sqrt(static_cast<double>(last))) + 1;
    const auto prime = prime_table(std::max(2 * cap + 1, root));
    auto options = candidates(prime);
    std::vector<unsigned> primes;
    for (unsigned p = 2; p <= root; ++p) if (prime[p]) primes.push_back(p);
    unsigned record = 0;
    U64 at = 0;
    for (unsigned n = 3; n <= std::min<U64>(last, cap); ++n) {
        unsigned least = 0;
        for (auto [t,d] : options) {
            if (t >= n) break;
            if (prime[n-d]) { least = t; break; }
        }
        if (!least) { std::cerr << "No witness found at " << n << '\n'; return 1; }
        if (least > record) { record = least; at = n; }
    }
    for (U64 first = cap + 1; first <= last; first += segment_size) {
        U64 low = first - cap;
        U64 high = std::min(last, first + segment_size - 1);
        PrimeSegment segment(low, high, primes);
        for (U64 n = first; n <= high; n += 64) {
            unsigned width = std::min<U64>(64, high + 1 - n);
            U64 todo = width == 64 ? ~U64{0} : (U64{1} << width) - 1;
            for (auto [t,d] : options) {
                U64 hit = todo & segment.window(n - d - low);
                if (hit && t > record) { record = t; at = n + __builtin_ctzll(hit); }
                todo &= ~hit;
                if (!todo) break;
            }
            if (todo) {
                std::cerr << "Candidate cap exhausted at " << n + __builtin_ctzll(todo) << '\n';
                return 1;
            }
        }
    }
    std::cout << "Checked 3 through " << last << ", max least t " << record << " at " << at << '\n';
}
