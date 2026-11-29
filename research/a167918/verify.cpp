// Enumerate the least witnesses k for A167918, in increasing prime order.
// Build with c++ -std=c++17 -O3 verify.cpp -o verify
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;

std::vector<u32> primes_through(u32 limit) {
    std::vector<bool> composite(limit + 1, false);
    std::vector<u32> primes;
    for (u32 p = 2; p <= limit; ++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        for (u64 j = u64(p) * p; j <= limit; j += p) composite[j] = true;
    }
    return primes;
}

struct Witness {
    u32 k = 0;
    u32 multiplier = 0;
};

int main(int argc, char** argv) {
    if (argc > 3) return 2;
    const unsigned long requested = argc > 1 ? std::stoul(argv[1]) : 1000000;
    if (requested == 0 || requested > 1000000) return 2;
    const u32 count = static_cast<u32>(requested);
    const bool print_table = argc == 3 && std::string(argv[2]) == "--table";
    if (argc == 3 && !print_table) return 2;

    // The first sum is odd. All subsequent sums equal twice an integer midpoint.
    const auto small = primes_through(std::max<u32>(32, 17 * count));
    if (small.size() < count + 1) throw std::runtime_error("insufficient seed primes");
    std::vector<u32> midpoint(count + 1);
    std::vector<Witness> result(count + 1);
    const u32 first_sum = small[0] + small[1];
    for (u32 k = 2; k < small.size(); ++k) {
        const u32 sum = small[k - 1] + small[k];
        if (sum % first_sum == 0) {
            result[1] = {k, sum / first_sum};
            break;
        }
    }
    std::vector<u32> pending;
    for (u32 n = 2; n <= count; ++n) {
        midpoint[n] = (small[n - 1] + small[n]) / 2;
        pending.push_back(n);
    }

    constexpr u32 block = 1U << 22;
    const auto divisors = primes_through(65536);
    u32 previous_prime = 3, previous_index = 2, last_midpoint = 3;
    for (u64 low = 5; !pending.empty(); low += block) {
        const u64 high = low + block;  // enumerate odd primes in [low, high)
        if (high > std::numeric_limits<u32>::max())
            throw std::runtime_error("search exceeded verified integer range");
        std::vector<bool> composite(block / 2, false);
        for (u32 p : divisors) {
            if (p == 2) continue;
            if (u64(p) * p >= high) break;
            u64 start = std::max(u64(p) * p, ((low + p - 1) / p) * p);
            if (start % 2 == 0) start += p;
            for (u64 j = start; j < high; j += 2 * p) composite[(j - low) / 2] = true;
        }

        // Close each gap only when its upper prime is known. A gap can cross a block boundary.
        const u32 first = last_midpoint + 1;
        std::vector<u32> witness_at(high - first, 0);
        for (u32 i = 0; i < composite.size(); ++i) {
            if (composite[i]) continue;
            const u32 p = static_cast<u32>(low + 2 * i);
            last_midpoint = static_cast<u32>((u64(previous_prime) + p) / 2);
            witness_at[last_midpoint - first] = previous_index;
            previous_prime = p;
            ++previous_index;
        }

        std::vector<u32> next;
        for (u32 n : pending) {
            const u32 m = midpoint[n];
            const u64 start = std::max<u64>(2, (u64(first) + m - 1) / m);
            for (u64 t = start; t * m <= last_midpoint; ++t) {
                const u32 k = witness_at[t * m - first];
                if (k) {
                    result[n] = {k, static_cast<u32>(t)};
                    break;
                }
            }
            if (!result[n].k) next.push_back(n);
        }
        pending.swap(next);
    }

    u32 largest_k_at = 1, largest_multiplier_at = 1;
    for (u32 n = 1; n <= count; ++n) {
        if (result[n].k <= n) throw std::runtime_error("invalid witness");
        if (result[n].k > result[largest_k_at].k) largest_k_at = n;
        if (result[n].multiplier > result[largest_multiplier_at].multiplier) largest_multiplier_at = n;
        if (print_table) std::cout << n << ' ' << result[n].k << ' ' << result[n].multiplier << '\n';
    }
    for (u32 n : {largest_k_at, largest_multiplier_at}) {
        std::cerr << "n=" << n << " k=" << result[n].k << " multiplier=" << result[n].multiplier << '\n';
    }
    std::cerr << "Verified all " << count << " starting indices.\n";
}
