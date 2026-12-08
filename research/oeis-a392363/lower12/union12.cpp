#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <vector>

constexpr int budget=18;
constexpr int words=12;
struct Mask {
    std::array<uint64_t,words> bits{};
    bool operator==(const Mask&) const = default;
    int count() const {
        int size=0;
        for (const auto value:bits) size+=std::popcount(value);
        return size;
    }
    void add(int index) { bits[index/64] |= uint64_t(1)<<(index%64); }
};
struct Hash {
    size_t operator()(const Mask& mask) const {
        size_t value=0;
        for (auto word:mask.bits) value=value*1099511628211ULL+word;
        return value;
    }
};
bool merge(const Mask& used,const Mask& placement,int spare,Mask& merged,bool& covered) {
    covered=true;
    for(int column=0;column<words;++column) {
        auto added=placement.bits[column]&~used.bits[column];
        if(added) {
            covered=false;
            spare-=std::popcount(added);
            if(spare<0) return false;
        }
        merged.bits[column]=used.bits[column]|placement.bits[column];
    }
    return true;
}
std::vector<std::vector<Mask>> groups;
std::unordered_set<Mask,Hash> rejected;
Mask answer;
size_t states=0;
bool exhausted=false;
std::chrono::steady_clock::time_point deadline;
bool visit(const Mask& used) {
    if(rejected.contains(used)) return false;
    if (++states % 1024 == 0 && std::chrono::steady_clock::now() >= deadline) {
        exhausted=true;
        return false;
    }
    const int spare=budget-used.count();
    std::vector<Mask> best;
    for(const auto& group:groups) {
        bool satisfied=false;
        std::vector<Mask> available;
        for(const auto& choice:group) {
            Mask merged;
            bool covered;
            if(merge(used,choice,spare,merged,covered)) {
                if(covered) {
                    satisfied=true;
                    break;
                }
                if(best.empty() || available.size()<best.size()) available.push_back(merged);
            }
        }
        if(satisfied) continue;
        if(available.empty()) {
            if(rejected.size()<240000) rejected.insert(used);
            return false;
        }
        if(best.empty() || available.size()<best.size()) best=std::move(available);
    }
    if(best.empty()) {
        answer=used;
        return true;
    }
    std::stable_sort(best.begin(),best.end(),[](const auto& lhs,const auto& rhs){ return lhs.count()<rhs.count(); });
    for(const auto& child:best) {
        if(visit(child)) return true;
        if(exhausted) return false;
    }
    if(rejected.size()<240000) rejected.insert(used);
    return false;
}
int main(int argc,char** argv) {
    if(argc!=2) return 2;
    std::ifstream input(argv[1]);
    int total;
    if(!(input>>total)) return 2;
    groups.resize(total);
    for(auto& group:groups) {
        int count;
        input>>count;
        for(int j=0;j<count;++j) {
            int cells;
            input>>cells;
            Mask mask;
            for(int k=0;k<cells;++k) {
                int index;
                input>>index;
                if(index<0 || index>=words*64) return 2;
                mask.add(index);
            }
            group.push_back(mask);
        }
    }
    if(!input) return 2;
    std::stable_sort(groups.begin(),groups.end(),[](const auto& a,const auto& b){return a.size()<b.size();});
    deadline=std::chrono::steady_clock::now()+std::chrono::seconds(55);
    bool satisfiable=visit(Mask{});
    std::cout<<(exhausted?"TIMEOUT":satisfiable?"SAT":"UNSAT")<<" "<<states<<"\n";
    if(satisfiable) {
        for(int j=0;j<words*64;++j) if(answer.bits[j/64]&(uint64_t(1)<<(j%64))) std::cout<<j<<" ";
        std::cout<<"\n";
    }
}

