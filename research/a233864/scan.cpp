// Search odd prime preimages k=p, so sigma(k)=p+1, in increasing order.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using U64 = std::uint64_t;
using U32 = std::uint32_t;

class OddPrimes {
    // Bit i represents the odd number 2*i+1. One zero word pads window reads.
    std::vector<U64> words;
public:
    explicit OddPrimes(U64 maximum) : words((maximum / 2 + 64) / 64 + 1, ~U64{0}) {
        words[0] &= ~U64{1};
        for (U64 p = 3; p * p <= maximum; p += 2) {
            if (!test(p / 2)) continue;
            for (U64 i = p * p / 2; 2 * i + 1 <= maximum; i += p)
                words[i / 64] &= ~(U64{1} << (i % 64));
        }
        const U64 count = (maximum + 1) / 2;
        if (count % 64) words[count / 64] &= (U64{1} << (count % 64)) - 1;
        words.back() = 0;
    }

    bool test(U64 i) const { return (words[i / 64] >> (i % 64)) & 1; }

    U64 window(U64 i) const {
        const unsigned shift = i % 64;
        U64 low = words[i / 64] >> shift;
        return shift ? low | (words[i / 64 + 1] << (64 - shift)) : low;
    }
};

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Usage: scan LAST (4 through 1000000000)\n";
        return 2;
    }
    const std::string_view arg(argv[1]);
    U64 last;
    const auto parsed = std::from_chars(arg.data(), arg.data() + arg.size(), last);
    if (parsed.ec != std::errc{} || parsed.ptr != arg.data() + arg.size()
        || last < 4 || last > 1000000000) return 2;

    OddPrimes prime(4 * last + 129);
    std::vector<U32> early;
    for (U32 p = 3; p <= 5000 && p < 2 * last - 1; p += 2)
        if (prime.test(p / 2)) early.push_back(p);

    U64 largest = 0, at = 0, missing = 0;
    for (U64 base = 3; base < last; base += 64) {
        // The centres have odd-number indices i=n-1. Set bits still need a witness.
        const unsigned width = std::min<U64>(64, last - base);
        U64 todo = width == 64 ? ~U64{0} : (U64{1} << width) - 1;
        U64 last_tried = 1;
        for (U32 p : early) {
            const U64 h = (p + 1) / 2;
            if (!todo || h > base) break;
            const U64 found = todo & prime.window(base - h) & prime.window(base + h);
            if (found && p > largest) {
                largest = p;
                at = base + __builtin_ctzll(found) + 1;
            }
            todo &= ~found;
            last_tried = p;
        }
        while (todo) {
            const U64 i = base + __builtin_ctzll(todo);
            todo &= todo - 1;
            bool found = false;
            for (U64 p = last_tried + 2; p < 2 * i; p += 2) {
                if (!prime.test(p / 2)) continue;
                const U64 h = (p + 1) / 2;
                if (!prime.test(i - h) || !prime.test(i + h)) continue;
                if (p > largest) {
                    largest = p;
                    at = i + 1;
                }
                found = true;
                break;
            }
            if (!found) {
                ++missing;
                std::cout << "No prime preimage at " << i + 1 << '\n';
            }
        }
    }
    std::cout << "Checked 4 through " << last << ", missing " << missing
              << ", maximum least prime " << largest << " at n = " << at << '\n';
}
