// Compute A145355 with integer arithmetic; print each strict record.
#include <gmpxx.h>
#include <charconv>
#include <fstream>
#include <iostream>
#include <string_view>

bool read_index(std::string_view text, unsigned long& index) {
    const char* end = text.data() + text.size();
    auto result = std::from_chars(text.data(), end, index);
    return result.ec == std::errc{} && result.ptr == end && index >= 2;
}

int main(int argc, char** argv) {
    if (argc < 3 || argc > 4) return 2;
    unsigned long first, limit;
    if (!read_index(argv[1], first) || !read_index(argv[2], limit) || first > limit) {
        std::cerr << "Expected two indices with 2 <= FIRST <= LAST\n";
        return 2;
    }
    std::ifstream reference;
    unsigned long ref_index = 0;
    mpz_class ref_value;
    if (argc == 4) {
        if (first != 2) return 2;
        reference.open(argv[3]);
        if (!(reference >> ref_index >> ref_value) || ref_index != 2) return 2;
    }
    mpz_class factorial = 1, root, remainder, gap, value, best = 0;
    mpz_fac_ui(factorial.get_mpz_t(), first - 1);
    for (unsigned long n = first; ; ++n) {
        factorial *= n;
        mpz_sqrtrem(root.get_mpz_t(), remainder.get_mpz_t(), factorial.get_mpz_t());
        if (remainder > root) {
            gap = 2 * root + 1 - remainder;
            ++root;
        } else {
            gap = remainder;
        }
        if (gap == 0) return 1; // n! is nonsquare for n >= 2.
        value = (2 * root + gap) / (2 * gap);
        if (ref_index == n) {
            if (value != ref_value) {
                std::cerr << "reference mismatch at " << n << '\n';
                return 1;
            }
            if (reference >> ref_index >> ref_value) {
                if (ref_index != n + 1) return 2;
            } else {
                if (!reference.eof()) return 2;
                ref_index = 0;
            }
        }
        if (value > best) {
            best = value;
            std::cout << n << ' ' << value << std::endl;
        }
        if (n == limit) break;
    }
    std::cerr << "Checked " << first << " through " << limit << '\n';
}
