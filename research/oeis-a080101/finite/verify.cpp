#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

using Integer = std::uint64_t;

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "usage: verify witness.csv\n";
        return 2;
    }
    const auto start = std::chrono::steady_clock::now();
    constexpr Integer bound = 1'000'000'000'000;
    constexpr Integer root = 1'000'100;
    constexpr Integer limit = root * root;
    std::vector<bool> composite(root + 1, false);
    std::vector<Integer> primes;
    for (Integer n = 2; n <= root; ++n) {
        if (composite[n]) continue;
        primes.push_back(n);
        if (n * n > root) continue;
        for (Integer multiple = n * n; multiple <= root; multiple += n) {
            composite[multiple] = true;
        }
    }

    std::vector<Integer> powers;
    for (Integer p : primes) {
        for (Integer q = p * p; q <= limit; q *= p) {
            powers.push_back(q);
            if (q > limit / p) break;
        }
    }
    std::sort(powers.begin(), powers.end());
    if (std::adjacent_find(powers.begin(), powers.end()) != powers.end()) {
        std::cerr << "duplicate prime powers\n";
        return 2;
    }
    const auto first_above = std::upper_bound(powers.begin(), powers.end(), bound);
    const auto covered = static_cast<std::size_t>(first_above - powers.begin());
    if (covered == 0 || powers.size() - covered < 2) {
        std::cerr << "insufficient boundary coverage\n";
        return 2;
    }

    const auto is_prime = [&primes](Integer n) {
        if (n < 2) return false;
        for (Integer p : primes) {
            if (p * p > n) return true;
            if (n % p == 0) return false;
        }
        // Every prime through floor(sqrt(limit)) was generated.
        return true;
    };

    std::ofstream witnesses(argv[1]);
    if (!witnesses) {
        std::cerr << "cannot open witness file\n";
        return 2;
    }
    witnesses << "left,middle,right,prime\n";
    for (std::size_t i = 0; i < covered; ++i) {
        const Integer left = powers[i];
        const Integer middle = powers[i + 1];
        const Integer right = powers[i + 2];
        Integer witness = 0;
        for (Integer n = middle + 1; n < right; ++n) {
            if (is_prime(n)) {
                witness = n;
                break;
            }
        }
        if (witness == 0) {
            for (Integer n = left + 1; n < middle; ++n) {
                if (is_prime(n)) {
                    witness = n;
                    break;
                }
            }
        }
        if (witness == 0) {
            std::cerr << "no prime between endpoints: " << left << ","
                      << middle << "," << right << "\n";
            return 1;
        }
        witnesses << left << "," << middle << "," << right << "," << witness << "\n";
    }
    witnesses.close();
    if (!witnesses) {
        std::cerr << "witness output failed\n";
        return 2;
    }

    const auto elapsed = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - start);
    std::cout << "left_endpoint_bound=" << bound
              << "\nenumeration_limit=" << limit
              << "\nprime_powers_enumerated=" << powers.size()
              << "\ntriples_verified=" << covered
              << "\nlast_left=" << powers[covered - 1]
              << "\nfirst_above_bound=" << powers[covered]
              << "\nsecond_above_bound=" << powers[covered + 1]
              << "\nfirst_right_endpoint_above_bound=" << powers[covered]
              << "\nelapsed_seconds=" << elapsed.count() << "\n";
}
