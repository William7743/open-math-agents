#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>

constexpr unsigned order = 27;
using Mask = std::uint32_t;
constexpr Mask all = (Mask{1} << order) - 1;

struct Scan {
    std::array<Mask, order> adjacency{};
    std::array<Mask, order> nonneighbors{};
    Mask required_for_saturation = 0;
    std::uint64_t candidates = 0;
    std::uint64_t extensions = 0;
    std::uint64_t saturated_candidates = 0;
    std::uint64_t saturated_extensions = 0;

    bool independent_set(Mask remaining, unsigned needed) const {
        if (needed == 0) return true;
        while (static_cast<unsigned>(std::popcount(remaining)) >= needed) {
            const unsigned vertex = std::countr_zero(remaining);
            remaining &= remaining - 1;
            if (independent_set(remaining & nonneighbors[vertex], needed - 1)) return true;
        }
        return false;
    }

    void enumerate(Mask remaining, unsigned needed, Mask selected) {
        if (needed == 0) {
            ++candidates;
            const bool extends = !independent_set(all & ~selected, 7);
            extensions += extends;
            if ((selected & required_for_saturation) == required_for_saturation) {
                Mask dominated = selected;
                for (Mask vertices = selected; vertices != 0; vertices &= vertices - 1) {
                    dominated |= adjacency[std::countr_zero(vertices)];
                }
                if (dominated == all) {
                    ++saturated_candidates;
                    saturated_extensions += extends;
                }
            }
            return;
        }
        while (static_cast<unsigned>(std::popcount(remaining)) >= needed) {
            const unsigned vertex = std::countr_zero(remaining);
            remaining &= remaining - 1;
            enumerate(remaining & nonneighbors[vertex], needed - 1, selected | (Mask{1} << vertex));
        }
    }
};

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    const bool validate = argc == 2 && std::string(argv[1]) == "--validate-input";
    if (argc != 1 && !validate) return 4;
    unsigned validated = 0;
    std::string line;
    while (std::getline(std::cin, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (line.size() != 60 || line[0] != 'Z') return 1;
        for (std::size_t i = 1; i < line.size(); ++i) {
            if (line[i] < '?' || line[i] > '~') return 2;
        }
        if ((line.back() - '?') & 7) return 3;

        Scan scan;
        auto& adjacency = scan.adjacency;
        unsigned edges = 0;
        unsigned bit = 0;
        for (unsigned v = 1; v < order; ++v) {
            for (unsigned u = 0; u < v; ++u, ++bit) {
                if (((line[1 + bit / 6] - '?') >> (5 - bit % 6)) & 1) {
                    adjacency[u] |= Mask{1} << v;
                    adjacency[v] |= Mask{1} << u;
                    ++edges;
                }
            }
        }

        Mask eligible = 0;
        for (unsigned v = 0; v < order; ++v) {
            const Mask vertex = Mask{1} << v;
            scan.nonneighbors[v] = all & ~(vertex | adjacency[v]);
            if (std::popcount(adjacency[v]) <= 6) eligible |= vertex;
        }
        if (validate) {
            for (unsigned v = 0; v < order; ++v) {
                for (Mask ends = adjacency[v]; ends; ends &= ends - 1) {
                    if (adjacency[v] & adjacency[std::countr_zero(ends)]) return 5;
                }
            }
            if (scan.independent_set(all, 8)) return 6;
            ++validated;
            continue;
        }
        for (unsigned v = 0; v < order; ++v) {
            for (Mask others = scan.nonneighbors[v] & ~((Mask{1} << (v + 1)) - 1);
                 others != 0; others &= others - 1) {
                const unsigned u = std::countr_zero(others);
                if ((adjacency[u] & adjacency[v]) == 0) {
                    scan.required_for_saturation |= (Mask{1} << u) | (Mask{1} << v);
                }
            }
        }
        scan.enumerate(eligible, 7, 0);
        std::cout << edges << ' ' << scan.candidates << ' ' << scan.extensions << ' '
                  << scan.saturated_candidates << ' ' << scan.saturated_extensions << '\n';
    }
    if (validate) std::cout << validated << '\n';
    return std::cin.bad();
}
