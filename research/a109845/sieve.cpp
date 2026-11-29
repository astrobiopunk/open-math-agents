// Print the OEIS index and each prime divisor <= 2,000,000 for indices 6..4096.
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    constexpr unsigned bound = 2000000, last_index = 4096;
    std::vector<bool> composite(bound + 1);
    for (unsigned p = 2; p <= bound; ++p) {
        if (composite[p]) continue;
        for (std::uint64_t k = std::uint64_t(p) * p; k <= bound; k += p)
            composite[k] = true;

        unsigned x = 3 % p;  // a(2)
        for (unsigned n = 3; n <= last_index; ++n) {
            std::uint64_t square = std::uint64_t(x) * x;
            x = (n % 2 ? square + p - x - 1 : square + x + 1) % p;
            if (x == 0) {
                if (n >= 6) std::cout << n << ' ' << p << '\n';
                break;  // terms are pairwise coprime
            }
            if (n % 2 == 0 && x == 1) break;  // the remaining residues alternate -1, 1
        }
    }
}
