#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <vector>

struct Window {
    int p=0,q=0,S=0,P=0,T=0;
    long double s=0,t=0;
};
std::ostream& operator<<(std::ostream& out,const Window& w) {
    if (!w.q) return out<<"none";
    return out<<"p="<<w.p<<" q="<<w.q<<" L="<<w.q*w.q-w.p*w.p
              <<" S="<<w.S<<" P="<<w.P<<" T="<<w.T
              <<" S*ln(y)/L="<<w.s<<" T*ln(y)/L="<<w.t;
}
int main() {
    constexpr int bound=10000, N=bound*bound;
    // Zero denotes a prime for m>=2. Every composite has a factor <=10000.
    std::vector<std::uint16_t> least(N+1);
    for(int d=2;d<=bound;++d) if(!least[d])
        for(int m=d*d;m<=N;m+=d) if(!least[m]) least[m]=d;

    // Independent Eratosthenes sieve for pi. For d^3>y, y/d<y^(2/3)
    // and N^2 < 220000^3. Explicitly check the index bound below.
    constexpr int limit=220000;
    std::vector<int> pi(limit+1),primes;
    std::vector<bool> composite(limit+1);
    for(int d=2;d<=limit;++d) {
        if(!composite[d]) {
            if(d<=bound) primes.push_back(d);
            for(int k=d+d;k<=limit;k+=d) composite[k]=true;
        }
        pi[d]=pi[d-1]+!composite[d];
    }
    int badS=0,badT=0,tail=0;
    Window lastS,lastT,minS,maxT;
    long double nearS=10,nearT=10;
    for(std::size_t i=1;i<primes.size();++i) {
        const int p=primes[i-1],q=primes[i],x=p*p,y=q*q,L=y-x;
        Window w{p,q};
        for(int m=x+1;m<y;++m) {
            const int d=least[m];
            // A prime m>x always satisfies m^3>y. Avoid cubing large primes.
            if(!d) { ++w.P; ++w.S; }
            else if(1LL*d*d*d>y) ++w.S;
        }
        for(int d:primes) {
            if(d>p) break;
            if(1LL*d*d*d<=y) continue;
            if((y-1)/d>limit) { std::cerr<<"pi index overflow\n"; return 2; }
            w.T+=pi[(y-1)/d]-pi[x/d];
        }
        if(w.S!=w.P+w.T) { std::cerr<<"identity failed "<<w<<'\n'; return 1; }
        const long double ly=std::log((long double)y);
        w.s=w.S*ly/L; w.t=w.T*ly/L;
        nearS=std::min(nearS,std::abs(w.s-1.5L));
        nearT=std::min(nearT,std::abs(w.t-0.8L));
        if(2*w.S*ly<3*L) { ++badS; lastS=w; }
        if(5*w.T*ly>4*L) { ++badT; lastT=w; }
        if(q>=5000) {
            ++tail;
            if(!minS.q || w.s<minS.s) minS=w;
            if(!maxT.q || w.t>maxT.t) maxT=w;
        }
    }
    std::cout<<std::setprecision(16)
             <<"Adjacent primes q<=10000, last q="<<primes.back()
             <<", exact S=P+T checks passed="<<primes.size()-1<<'\n'
             <<"2 S ln(y) >= 3 L violations="<<badS<<", last "<<lastS<<'\n'
             <<"5 T ln(y) <= 4 L violations="<<badT<<", last "<<lastT<<'\n'
             <<"q>=5000 windows="<<tail<<"\nminimum S ratio "<<minS
             <<"\nmaximum T ratio "<<maxT<<'\n'
             <<"Numerical only (long double log), minimum absolute distances from 1.5 and 0.8: "
             <<nearS<<" and "<<nearT<<'\n';
}
