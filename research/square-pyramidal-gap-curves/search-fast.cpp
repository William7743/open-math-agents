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
constexpr std::array<bool, M> square_residues() {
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
    constexpr auto squares_mod64 = square_residues<64>();
    i64 tested = 0;

    i64 sign_lower = -300000000;
    i64 sign_upper = 300000000;
    while (sign_lower + 1 < sign_upper) {
        const i64 mid = (sign_lower + sign_upper) / 2;
        if (times12_p(mid) <= 12 * z) {
            sign_lower = mid;
        } else {
            sign_upper = mid;
        }
    }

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
            for (const i64 sign : {1LL, -1LL}) {
                const i64 first = sign > 0 ? lower : std::max(lower, sign_upper);
                const i64 last = sign > 0 ? std::min(upper, sign_lower) : upper;
                if (first > last || value != (sign > 0 ? root_plus : root_minus)) {
                    continue;
                }
                const i64 c0 = first + mod(r - first, modulus);
                const i64 signed_d = sign * d;
                const i128 difference = 12 * z - times12_p(c0);
                i128 v2 = (difference / signed_d - d_square + 1) / 3;

                // Along a progression with stride 3d, the quotient's first
                // three forward differences are polynomials in the index.
                i64 delta_v2 = -sign * (12 * c0 * c0 + 12 * c0 + 2 +
                    (12 * c0 + 6) * modulus + 4 * modulus * modulus);
                i64 delta2_v2 = -sign * (24 * c0 * modulus + 12 * modulus +
                    24 * modulus * modulus);
                const i64 delta3_v2 = -sign * 24 * modulus * modulus;
                for (i64 c = c0; c <= last; c += modulus) {
                    if (v2 >= 0) {
                        const i64 low_bits = static_cast<std::uint64_t>(v2) & 63;
                        if (((low_bits ^ d) & 1) != 0 && squares_mod64[low_bits] &&
                            squares[v2 % square_modulus]) {
                            ++tested;
                            i64 v = static_cast<i64>(std::sqrt(static_cast<long double>(v2)));
                            while (static_cast<i128>(v) * v < v2) {
                                ++v;
                            }
                            if (static_cast<i128>(v) * v == v2) {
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
                    }
                    v2 += delta_v2;
                    delta_v2 += delta2_v2;
                    delta2_v2 += delta3_v2;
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


