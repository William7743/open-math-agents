// Finite checks for OEIS A352968. No extrapolation beyond this prefix is implied.
// Compile with g++ -std=c++17 -O3 -DNDEBUG ratios32.cpp -o ratios32
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int length = 10'000'000;
constexpr int limit = 3 * length;  // Storage cap, not an assumed theorem.
constexpr int naive_length = 1'000;
constexpr int fixed_length = 500'000;
// A cursor can advance once past limit by at most limit. Sieve products
// are guarded by division, and d*q below never exceeds the incoming minimum.
static_assert(limit <= std::numeric_limits<int>::max() / 2);
static_assert(limit / 65536 < 65536);  // Smallest factor of any composite fits.
static_assert(length >= fixed_length && fixed_length >= naive_length);
using Triple = std::array<int, 3>;
struct Frequency {
    int count = 0;
    int first_index = 0;
};

void verify_naively(const std::vector<int>& a) {
    std::vector<int> prefix{0, 1, 2, 3};
    std::set<int> used{1, 2, 3};
    for (int i = 4; i <= naive_length; ++i) {
        const int controller = std::min(prefix[i - 2], prefix[i - 1]);
        int candidate = 1;
        while (candidate <= limit &&
               (used.count(candidate) || std::gcd(controller, candidate) == 1)) {
            ++candidate;
        }
        if (candidate > limit || candidate != a[i]) {
            throw std::runtime_error("naive mismatch at i=" + std::to_string(i));
        }
        prefix.push_back(candidate);
        used.insert(candidate);
    }
}
}  // namespace

int main() try {
    // For x >= 2, factor[x] is zero exactly when x is prime.
    std::vector<std::uint16_t> factor(limit + 1);
    for (int p = 2; p <= limit / p; ++p) {
        if (factor[p] != 0) continue;
        for (int j = p * p; j <= limit; j += p) {
            if (!factor[j]) factor[j] = static_cast<std::uint16_t>(p);
        }
    }

    // One-based sequence and inverse positions. Zero denotes an unseen value.
    std::vector<int> a(length + 1), position(limit + 1), cursor(limit + 1);
    for (int i = 1; i <= 3; ++i) a[i] = position[i] = i;
    for (int i = 4; i <= length; ++i) {
        int remaining = std::min(a[i - 2], a[i - 1]);
        int best = limit + 1;
        // Admissible values are the union of unused multiples of the
        // controller's prime factors. Each cursor only skips used values.
        while (remaining > 1) {
            const int p = factor[remaining] ? factor[remaining] : remaining;
            int& candidate = cursor[p];
            if (!candidate) candidate = p;
            while (candidate <= limit && position[candidate]) candidate += p;
            best = std::min(best, candidate);
            do {
                remaining /= p;
            } while (remaining % p == 0);
        }
        if (best > limit || position[best]) {
            throw std::runtime_error("cap exceeded or duplicate at i=" + std::to_string(i));
        }
        position[best] = i;
        a[i] = best;
    }
    verify_naively(a);
    std::cout << "N " << length << " max " << *std::max_element(a.begin(), a.end())
              << " naive matched " << naive_length << '\n';

    std::map<std::string, int> counts;
    std::map<Triple, Frequency> frequencies;
    Triple maxima{}, maximum_indices{};
    std::vector<int> records;
    auto show_window = [&](int i) {
        std::cout << " i=" << i << " window";
        for (int j = i - 2; j <= i + 2; ++j) std::cout << ' ' << a[j];
        std::cout << '\n';
    };
    auto missing_count = [&](int i, int c) {
        int missing = 0;
        for (int d = 2; d <= c; ++d) {
            const int index = position[d * a[i]];
            if (!index || index >= i) ++missing;
        }
        return missing;
    };
    for (int i = 4; i <= length - 2; ++i) {
        const int q = a[i];
        if (factor[q]) continue;
        ++counts["prime"];
        const int incoming = std::min(a[i - 2], a[i - 1]);
        auto check = [&](const char* name, bool failed) {
            int& count = counts[name];
            if (failed && ++count <= 4) {
                std::cout << name;
                show_window(i);
            }
        };
        check("nondiv_m", incoming % q != 0);
        check("nondiv_u", a[i + 1] % q != 0);
        check("nondiv_v", a[i + 2] % q != 0);
        if (incoming % q || a[i + 1] % q || a[i + 2] % q) {
            throw std::runtime_error("nonintegral ratio at i=" + std::to_string(i));
        }
        const int c = incoming / q, r = a[i + 1] / q, s = a[i + 2] / q;
        check("r_ne_c+1", r != c + 1);
        check("s_ne_r+1", s != r + 1);
        check("r_lt_c", r < c);
        check("missing_2_to_c", missing_count(i, c) != 0);
        const Triple triple{c, r, s};
        auto& frequency = frequencies[triple];
        if (++frequency.count == 1) frequency.first_index = i;
        if (c > maxima[0]) records.push_back(i);
        for (int k = 0; k < 3; ++k) {
            if (triple[k] > maxima[k]) {
                maxima[k] = triple[k];
                maximum_indices[k] = i;
            }
        }
    }
    for (const auto& [name, count] : counts) std::cout << name << ' ' << count << '\n';
    for (int k = 0; k < 3; ++k) {
        std::cout << "max " << "crs"[k] << ' ' << maxima[k];
        show_window(maximum_indices[k]);
    }
    for (const auto& [t, frequency] : frequencies) {
        std::cout << t[0] << ',' << t[1] << ',' << t[2] << " count=" << frequency.count;
        show_window(frequency.first_index);
    }
    // Strict records in c among prime entries starting at i=4, in time order.
    for (int i : records) {
        const int q = a[i], c = std::min(a[i - 2], a[i - 1]) / q;
        std::cout << "record i=" << i << " q=" << q << " c=" << c
                  << " r=" << a[i + 1] / q << " s=" << a[i + 2] / q
                  << " missing_d=" << missing_count(i, c) << '\n';
    }
    int fixed = 0;
    for (int i = 1; i <= fixed_length; ++i) {
        if (a[i] == i) ++fixed;
    }
    std::cout << "fixed points i=1.." << fixed_length << " count=" << fixed << '\n';
    return 0;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
