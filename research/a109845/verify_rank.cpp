// Certify independence of critical-value square classes using Legendre symbols.
#include <utility>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Row = std::vector<Word>;

bool prime(unsigned n) {
    if (n < 2 || n % 2 == 0) return n == 2;
    for (unsigned d = 3; Word(d) * d <= n; d += 2)
        if (n % d == 0) return false;
    return true;
}

// Binary Jacobi algorithm. The caller supplies a prime q and 0 < x < q.
bool nonsquare(unsigned x, unsigned q) {
    bool negative = false;
    while (x != 0) {
        int twos = __builtin_ctz(x);
        x >>= twos;
        if ((twos & 1) && (q % 8 == 3 || q % 8 == 5)) negative = !negative;
        if (x % 4 == 3 && q % 4 == 3) negative = !negative;
        unsigned remainder = q % x;
        q = x;
        x = remainder;
    }
    return negative;
}

unsigned apply_map(unsigned x, int sign, unsigned q) {
    Word square = Word(x) * x;
    return (sign > 0 ? square + x + 1 : square + q - x - 1) % q;
}

bool character_row(unsigned q, unsigned depth, Row& row) {
    // With q odd, exactly one of q+1 or 3q+1 is divisible by 4.
    unsigned quarter = (q % 4 == 3 ? q + 1 : 3 * q + 1) / 4;
    for (int inner : {1, -1}) {
        int outer = inner;
        unsigned x = inner > 0 ? q + 1 - quarter : q - 1 - quarter;
        x %= q;
        for (unsigned j = 0; j < depth; ++j) {
            // At level 1 the discriminant is -4 times the critical value.
            // At every higher level the omitted multiplier is a rational square.
            unsigned value = j == 0 ? (4 * Word(q - x)) % q : x;
            if (value == 0) return false;
            unsigned col = 2 * j + (outer < 0);
            if (nonsquare(value, q)) row[col / 64] |= Word(1) << (col % 64);
            outer = -outer;
            x = apply_map(x, outer, q);
        }
    }
    return true;
}

bool add_row(Row row, std::vector<Row>& basis) {
    for (std::size_t w = row.size(); w-- > 0;) {
        while (row[w]) {
            unsigned col = 64 * w + 63 - __builtin_clzll(row[w]);
            if (basis[col].empty()) {
                basis[col] = std::move(row);
                return true;
            }
            for (std::size_t i = 0; i <= w; ++i) row[i] ^= basis[col][i];
        }
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc > 2) return 2;
    unsigned depth = argc == 2 ? std::stoul(argv[1]) : 4096;
    if (depth == 0 || depth > 4096) return 2;
    unsigned columns = 2 * depth;
    std::vector<Row> basis(columns);
    unsigned rank = 0, tested = 0, skipped = 0;
    for (unsigned q = 100000001; q < 102000000; q += 2) {
        if (!prime(q)) continue;
        ++tested;
        Row row((columns + 63) / 64);
        if (!character_row(q, depth, row)) {
            ++skipped;
            continue;
        }
        if (add_row(std::move(row), basis)) ++rank;
        if (rank == columns) {
            std::cout << "depth=" << depth << " rank=" << rank << " tested=" << tested
                      << " nonunit_rows_skipped=" << skipped << " last_prime=" << q << '\n';
            return 0;
        }
    }
    std::cerr << "prime range exhausted at rank " << rank << '\n';
    return 1;
}
