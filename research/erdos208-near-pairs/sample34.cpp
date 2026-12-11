#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;

struct Node { int p, next; };
struct Hit { int m, first; };

static int isqrt(int n) {
    int r = int(sqrt(double(n)));
    while ((r+1)*(r+1) <= n) ++r;
    while (r*r > n) --r;
    return r;
}

int main() {
    constexpr int limit = (1<<24) + 9*24;
    vector<int> head(limit+1, -1);
    vector<Node> nodes;
    vector<bool> composite(isqrt(limit)+1);
    // Build all prime-square divisor lists once, independently of the anchors.
    for (int p=2; p*p<=limit; ++p) {
        if (composite[p]) continue;
        for (int j=p*p; j<=limit/j; j+=p) composite[j]=true;
        if (p<=14) continue;
        for (int m=p*p; m<=limit; m+=p*p) {
            nodes.push_back({p,head[m]});
            head[m]=int(nodes.size())-1;
        }
    }
    for (int L=14; L<=24; ++L) {
        const int lo=max(1<<(L-2),25*L*L), hi=1<<L;
        const int start=(lo+L-1)/L*L;
        vector<Hit> hits;
        // Lists are descending, so the head determines membership.
        for (int m=start+1; m<=hi+9*L; ++m)
            if (head[m]>=0 && nodes[head[m]].p>L) hits.push_back({m,head[m]});
        int count=0, maxU=-1,maxV=-1,xU=0,xV=0,overU=0,overV=0,maxW=0;
        size_t left=0,right=0;
        for (int X=start; X<=hi; X+=L) {
            ++count;
            const int Y=X+9*L;
            while (left<hits.size() && hits[left].m<=X) ++left;
            while (right<hits.size() && hits[right].m<=Y) ++right;
            int U=0,V=0;
            auto check=[&](bool ok,const char* what,int u,int v,int p,int q) {
                if (!ok) {
                    cerr<<what<<" L="<<L<<" X="<<X<<" u="<<u<<" v="<<v
                        <<" p="<<p<<" q="<<q<<'\n';
                    exit(1);
                }
            };
            for (size_t i=left; i<right; ++i) {
                const int u=hits[i].m;
                bool small=false, large=false;
                for (size_t j=i+1; j<right && hits[j].m-u<=7; ++j) {
                    const int v=hits[j].m;
                    for (int s=hits[i].first; s>=0 && nodes[s].p>L; s=nodes[s].next)
                    for (int t=hits[j].first; t>=0 && nodes[t].p>L; t=nodes[t].next) {
                        const int p=nodes[s].p,q=nodes[t].p,P=p*p,Q=q*q;
                        if (1LL*P*Q<=Y) {
                            small=true;
                            check(X+(P-X%P)==u && X+(Q-X%Q)==v,"offset",u,v,p,q);
                        } else {
                            large=true;
                            const int a=u/P,b=v/Q;
                            check(1LL*a*b<Y && isqrt(X/a)+1==p && isqrt(X/b)+1==q,
                                  "cofactor",u,v,p,q);
                        }
                    }
                }
                U+=small; V+=large;
            }
            if (U>maxU) {maxU=U; xU=X;}
            if (V>maxV) {maxV=V; xV=X;}
            overU+=3*U>L; overV+=3*V>L;
            // Slide both ends of (x,x+8L] through the sorted distinct hits.
            size_t first=left,last=left;
            for (int x=X; x<X+L; ++x) {
                while (first<right && hits[first].m<=x) ++first;
                while (last<right && hits[last].m<=x+8*L) ++last;
                int w=int(last-first);
                check(w<=L+U+V,"window",x,w,U,V);
                maxW=max(maxW,w);
            }
        }
        cout<<"L="<<L<<" anchors="<<count<<" maxU="<<maxU<<" X_U="<<xU
            <<" maxV="<<maxV<<" X_V="<<xV<<" 3U>L="<<overU<<" 3V>L="<<overV
            <<" maxWindow="<<maxW<<endl;
    }
}

