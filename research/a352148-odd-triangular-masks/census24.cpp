#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Wide = __uint128_t;
constexpr unsigned modulus = 15015; // 3 * 5 * 7 * 11 * 13.

std::string decimal(Wide value) {
    std::string result;
    do {
        result += char('0' + value % 10);
        value /= 10;
    } while (value != 0);
    std::reverse(result.begin(), result.end());
    return result;
}

Wide integer_sqrt(Wide value) {
    const auto high = static_cast<uint64_t>(value >> 64);
    const unsigned bit_length = high ? 128 - __builtin_clzll(high)
                                     : 64 - __builtin_clzll(static_cast<uint64_t>(value));
    Wide root = Wide(1) << ((bit_length + 1) / 2);
    while (true) {
        const Wide next = (root + value / root) / 2;
        if (next >= root) return root;
        root = next;
    }
}

int main(int argc, char** argv) {
    if (argc != 2 && argc != 3) return 2;
    const int digits = std::stoi(argv[1]);
    const bool unfiltered = argc == 3 && std::string(argv[2]) == "--no-sieve";
    if (digits < 1 || digits > 30 || (argc == 3 && !unfiltered)) return 2;
    std::array<Wide, 30> powers{};
    std::array<unsigned, 30> powers_mod{};
    Wide limit = 1;
    for (int i = 0; i < digits; ++i) {
        powers[i] = limit;
        powers_mod[i] = limit % modulus;
        limit *= 10;
    }
    std::array<bool, modulus> square_residue{};
    for (unsigned i = 0; i < modulus; ++i) square_residue[i * i % modulus] = true;
    std::array<std::vector<unsigned>, modulus> possible_digits;
    for (unsigned residue = 0; residue < modulus; ++residue) {
        for (unsigned d = 1; d <= 9; ++d) {
            if (unfiltered || square_residue[(8 * d * residue + 1) % modulus]) {
                possible_digits[residue].push_back(d);
            }
        }
    }

    Wide mask = 0;
    unsigned residue = 0;
    uint64_t gray = 0;
    uint64_t tested = 0;
    std::vector<uint64_t> hits{0};
    for (uint64_t i = 1; i < (uint64_t(1) << digits); ++i) {
        // The transition between consecutive Gray codes flips bit ctz(i).
        const unsigned bit = __builtin_ctzll(i);
        gray ^= uint64_t(1) << bit;
        if (gray & (uint64_t(1) << bit)) {
            mask += powers[bit];
            residue += powers_mod[bit];
        } else {
            mask -= powers[bit];
            residue += modulus - powers_mod[bit];
        }
        if (residue >= modulus) residue -= modulus;

        for (unsigned digit : possible_digits[residue]) {
            ++tested;
            const Wide discriminant = 8 * digit * mask + 1;
            const Wide root = integer_sqrt(discriminant);
            if (root * root == discriminant) hits.push_back((root - 1) / 2);
        }
    }

    std::sort(hits.begin(), hits.end());
    std::cout << "T < " << decimal(limit) << ", m <= " << decimal((integer_sqrt(8 * (limit - 1) + 1) - 1) / 2) << '\n';
    std::cout << "positive_candidates " << 9 * ((uint64_t(1) << digits) - 1)
              << ", exact_square_checks " << tested << ", solutions_including_zero " << hits.size() << '\n';
    std::cout << "m T core trailing_zeros H2_counterexample\n";
    unsigned odd_cores = 0;
    unsigned trailing_zeros = 0;
    unsigned odd_nonunit_cores = 0;
    unsigned h2_counterexamples = 0;
    for (uint64_t m : hits) {
        uint64_t core = m;
        uint64_t scale = 1;
        unsigned zeros = 0;
        while (core && core % 10 == 0) {
            core /= 10;
            scale *= 10;
            ++zeros;
        }
        const bool odd_core = core % 2 != 0;
        const bool h2 = odd_core && core != 1 && m > 1095 && scale <= 5 * core;
        odd_cores += odd_core;
        trailing_zeros += zeros > 0;
        odd_nonunit_cores += odd_core && core != 1;
        h2_counterexamples += h2;
        std::cout << m << ' ' << decimal(Wide(m) * (Wide(m) + 1) / 2)
                  << ' ' << core << ' ' << zeros << ' ' << h2 << '\n';
    }
    std::cout << "odd_core " << odd_cores << ", odd_nonunit_core " << odd_nonunit_cores
              << ", positive_m_with_trailing_zero " << trailing_zeros
              << ", H2_counterexamples " << h2_counterexamples << '\n';
    return h2_counterexamples ? 1 : 0;
}
