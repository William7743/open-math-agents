#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

using i64 = std::int64_t;
using i128 = __int128_t;

i64 mod(i64 n, i64 m) {
    const i64 r = n % m;
    return r < 0 ? r + m : r;
}

i128 times12_p(i64 c) {
    return static_cast<i128>(2) * c * (c + 1) * (2 * c + 1);
}

i128 p(i64 n) {
    return static_cast<i128>(n) * (n + 1) * (2 * n + 1) / 6;
}

template <std::size_t M>
std::array<bool, M> square_residues() {
    std::array<bool, M> squares{};
    for (std::size_t n = 0; n < M; ++n) {
        squares[n * n % M] = true;
    }
    return squares;
}

bool search(i64 z, i64 lower, i64 upper, i64 start_d, i64 bound_d) {
    const auto start = std::chrono::steady_clock::now();
    constexpr i64 square_modulus = 64 * 9 * 5 * 7 * 11;
    const auto squares = square_residues<square_modulus>();
    i64 tested = 0;

    if (start_d == 1) {
        for (i64 c = lower; c <= upper; ++c) {
            if (times12_p(c) == 12 * z) {
                std::cout << "HIT " << z << " -1 0 " << c << std::endl;
                return true;
            }
        }
    }
    for (i64 d = start_d; d <= bound_d; ++d) {
        const i64 d_square = d * d;
        const i64 modulus = 3 * d;
        const i64 root_plus = mod(12 * z - d * (d_square - 1), modulus);
        const i64 root_minus = mod(12 * z + d * (d_square - 1), modulus);

        // Recurrence for 12P(r), whose first three forward differences at r=0
        // are 12, 36, and 24, respectively.
        i64 value = 0;
        i64 delta = 12 % modulus;
        i64 delta2 = 36 % modulus;
        const i64 delta3 = 24 % modulus;
        for (i64 r = 0; r < modulus; ++r) {
            if (value == root_plus || value == root_minus) {
                const i64 c0 = lower + mod(r - lower, modulus);
                for (i64 c = c0; c <= upper; c += modulus) {
                    const i128 difference = 12 * z - times12_p(c);
                    const i64 signed_d = difference >= 0 ? d : -d;
                    if ((signed_d > 0 && value != root_plus) ||
                        (signed_d < 0 && value != root_minus)) {
                        continue;
                    }
                    const i128 three_v2 = difference / signed_d - d_square + 1;
                    if (three_v2 < 0) {
                        continue;
                    }
                    const i128 v2 = three_v2 / 3;
                    if (((v2 ^ d) & 1) == 0 || !squares[v2 % square_modulus]) {
                        continue;
                    }
                    ++tested;
                    i64 v = static_cast<i64>(std::sqrt(static_cast<long double>(v2)));
                    while (static_cast<i128>(v) * v < v2) {
                        ++v;
                    }
                    if (static_cast<i128>(v) * v != v2) {
                        continue;
                    }
                    const i64 a = (signed_d + v - 1) / 2;
                    const i64 b = (signed_d - v - 1) / 2;
                    if (p(a) + p(b) + p(c) != z) {
                        std::cerr << "INTERNAL ERROR: failed independent formula check" << std::endl;
                        std::abort();
                    }
                    std::cout << "HIT " << z << ' ' << a << ' ' << b << ' ' << c
                              << " d=" << signed_d << " v=" << v << std::endl;
                    return true;
                }
            }
            value += delta;
            if (value >= modulus) {
                value -= modulus;
            }
            delta += delta2;
            if (delta >= modulus) {
                delta -= modulus;
            }
            delta2 += delta3;
            if (delta2 >= modulus) {
                delta2 -= modulus;
            }
        }
    }
    const std::chrono::duration<double> time = std::chrono::steady_clock::now() - start;
    std::cout << "MISS " << z << " C=" << lower << ".." << upper
              << " |d|=" << start_d << ".." << bound_d
              << " square_tests=" << tested << " seconds=" << time.count() << std::endl;
    return false;
}

int main(int argc, char **argv) {
    if (argc < 6) {
        std::cerr << "Usage: search-wide.exe lower_c upper_c start_d end_d z [z ...]" << std::endl;
        return 2;
    }
    const i64 lower = std::stoll(argv[1]), upper = std::stoll(argv[2]);
    const i64 start_d = std::stoll(argv[3]);
    const i64 end_d = std::stoll(argv[4]);
    if (lower < -300000000 || upper >= 300000000 || lower > upper || start_d < 1 || end_d < start_d || end_d > 1000000) {
        std::cerr << "Index bounds must lie in [-300000000, 299999999] and d bounds in [1, 1000000]" << std::endl;
        return 2;
    }
    for (int n = 5; n < argc; ++n) {
        const i64 z = std::stoll(argv[n]);
        if (z < -1000000000 || z > 1000000000) {
            std::cerr << "Targets must have absolute value at most 1000000000" << std::endl;
            return 2;
        }
        search(z, lower, upper, start_d, end_d);
    }
}

