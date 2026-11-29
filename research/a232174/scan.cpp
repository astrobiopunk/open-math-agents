// Compare exact counts with Sun's table, then look for two distinct witnesses per n.
#include <array>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string_view>
#include <vector>

using U64 = std::uint64_t;

U64 multiply_mod(U64 a, U64 b, U64 modulus) {
    return static_cast<unsigned __int128>(a) * b % modulus;
}

U64 power_mod(U64 a, U64 exponent, U64 modulus) {
    U64 result = 1;
    while (exponent > 0) {
        if (exponent & 1) result = multiply_mod(result, a, modulus);
        a = multiply_mod(a, a, modulus);
        exponent >>= 1;
    }
    return result;
}

class PrimeTest {
    std::vector<bool> small;

public:
    PrimeTest() : small(16000001, true) {
        small[0] = small[1] = false;
        for (U64 p = 2; p * p < small.size(); ++p) {
            if (small[p]) {
                for (U64 k = p * p; k < small.size(); k += p) small[k] = false;
            }
        }
    }

    bool operator()(U64 value) const {
        if (value < small.size()) return small[value];
        constexpr std::array<unsigned, 12> bases{2,3,5,7,11,13,17,19,23,29,31,37};
        for (auto p : bases) {
            if (value % p == 0) return false;
        }
        U64 odd = value - 1;
        unsigned shifts = 0;
        while (!(odd & 1)) {
            odd >>= 1;
            ++shifts;
        }
        // The first strong pseudoprime to these twelve bases exceeds 2^64.
        for (auto p : bases) {
            U64 r = power_mod(p, odd, value);
            if (r == 1 || r == value - 1) continue;
            for (unsigned k = 1; k < shifts && r != value - 1; ++k) {
                r = multiply_mod(r, r, value);
            }
            if (r != value - 1) return false;
        }
        return true;
    }
};

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: scan LAST b232174.txt\n";
        return 2;
    }
    U64 last;
    const std::string_view arg(argv[1]);
    auto parsed = std::from_chars(arg.data(), arg.data() + arg.size(), last);
    // All values tested are < n^3. Keep all arithmetic within 64 bits.
    if (parsed.ec != std::errc{} || parsed.ptr != arg.data() + arg.size()
        || last < 10000 || last > 2000000) return 2;
    std::ifstream table(argv[2]);
    if (!table) return 2;
    PrimeTest prime;
    U64 record_y = 0, record_n = 0;
    for (U64 n = 1; n <= last; ++n) {
        U64 count = 0;
        for (U64 y = 1; y < n; ++y) {
            U64 x = n - y;
            if (!prime(x + n * y) || !prime(x * x + n * y * y)) continue;
            if (count == 0 && y > record_y) {
                record_y = y;
                record_n = n;
            }
            ++count;
            if (n > 10000 && count == 2) break;
        }
        if (n <= 10000) {
            U64 index, expected;
            if (!(table >> index >> expected) || index != n || expected != count) {
                std::cerr << "Reference mismatch at " << n << '\n';
                return 1;
            }
        }
        if (n >= 2 && count < 2)
            std::cout << "n " << n << " exact count " << count << '\n';
        if (n >= 2 && count == 0) return 1;
    }
    std::cout << "Checked through " << last << ". Max least y = " << record_y
              << " at n = " << record_n << ".\n";
}
