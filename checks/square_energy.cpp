// Certificate for progressions of three squares in actions of exponent 3, 4 or 5.
// Input lines are the exponent, prime count, row count and (integer) target,
// the ordered primes, and rows x y z weight.  No floating point is used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using Int = std::int64_t;
using Bits = std::uint32_t;
void check(bool ok) {
    if (!ok) throw std::runtime_error("Invalid energy certificate");
}

template<int k>
struct Word {
    Bits lo = 0, hi = 0, top = 0;
    void put(int i, int e) {
        if (e & 1) lo |= Bits(1) << i;
        if (e & 2) hi |= Bits(1) << i;
        if (e & 4) top |= Bits(1) << i;
    }
    int get(int i) const {
        return ((lo >> i)&1) + 2*((hi >> i)&1) + 4*((top >> i)&1);
    }
    // Scalar product of two residue vectors, modulo k.
    int dot(Word v) const {
        int t = __builtin_popcount(lo & v.lo)
              + 2 * (__builtin_popcount(lo & v.hi) + __builtin_popcount(hi & v.lo));
        if (k == 3) t += __builtin_popcount(hi & v.hi);
        if (k == 5) {
            t += 4*(__builtin_popcount(hi & v.hi) + __builtin_popcount(lo & v.top)
                   + __builtin_popcount(top & v.lo));
            t += 3*(__builtin_popcount(hi & v.top) + __builtin_popcount(top & v.hi));
            t += __builtin_popcount(top & v.top);
        }
        return t % k;
    }
};

template<int k> struct Certificate {
    struct Test {
        Word<k> a,b;
        int weight;
        bool early;
    };
    std::vector<std::vector<Test>> at;
    Int nodes = 0;
    int target = 0;
    void search(int i, Word<k> values, int cost, bool real) {
        ++nodes;
        check(i < (int)at.size());
        std::array<int,k> next;
        next.fill(cost);
        for (const auto &e : at[i]) {
            const int x = e.a.dot(values), y = e.b.dot(values);
            const int a = e.a.get(i), b = e.b.get(i);
            for (int j=0; j<k; ++j) {
                int u=(x+a*j)%k, v=(y+b*j)%k;
                if (k==3) {
                    // The first two entries are fully known before the last.
                    // Pay four if they agree. At the last step only the
                    // comparison of the third with the first two remains.
                    if (e.early) {
                        if (u==v) next[j] += 4*e.weight;
                    } else if (u==0 && v==0) next[j] += 5*e.weight;
                    else if (u==0 || v==0) next[j] += 4*e.weight;
                } else if (k==5) {
                    // Three cyclic distances, one for each unordered pair.
                    // Charge 223 early when the first two values coincide.
                    if (e.early) {
                        if (u==v) next[j] += 223*e.weight;
                    } else {
                        auto near=[](int a,int b){
                            return (a+1)%5==b || (b+1)%5==a;
                        };
                        int same=(u==0)+(v==0)+(u==v);
                        int step=near(u,0)+near(v,0)+near(u,v);
                        int full=same==3 ? 1394 : same==1 ? (step==2 ? 947 : 223)
                                                        : (step==2 ? 361 : 0);
                        next[j] += (full-223*(u==v))*e.weight;
                    }
                } else {
                    // One unit unless there is an antipodal pair, two if all equal.
                    if (u!=2 && v!=2 && (u+2)%4!=v)
                        next[j] += (1+(u==0 && v==0))*e.weight;
                }
            }
            if (*std::min_element(next.begin(),next.end())>=target) return;
        }
        for (int j=0; j<k; ++j) {
            if (next[j]>=target || (real && j>k/2)) continue;
            Word<k> w=values;
            w.put(i,j);
            search(i+1,w,next[j],real && (2*j)%k==0);
        }
    }

    void run() {
        int n,m;
        std::cin>>n>>m>>target;
        if (k==3) check(n==25 && m==80 && target==160080);
        else if (k==4) check(n==27 && m==98 && target==8);
        else check(n==22 && m==57 && target==5757000);
        at.resize(n);
        std::vector<int> primes(n);
        for (auto &p : primes) {
            std::cin>>p;
            check(p>1 && p<=1000000000);
            for (int d=2; d<=p/d; ++d) check(p%d!=0);
        }
        check((int)std::set<int>(primes.begin(),primes.end()).size()==n);
        int total=0;
        for (int l=0; l<m; ++l) {
            Int x,y,z;
            Test test{};
            std::cin>>x>>y>>z>>test.weight;
            check(bool(std::cin) && 0<x && x<z && z<y && y<=1000000000);
            check(x*x+y*y==2*z*z);
            check(test.weight>0 && test.weight<=100000);
            total+=test.weight;
            Int v[3]={x,y,z};
            int words[3][32]={};
            int last[3]={-1,-1,-1};
            for (int i=0; i<n; ++i) {
                int count=0;
                for (int a=0; a<3; ++a) {
                    int r=0;
                    while (v[a]%primes[i]==0) {v[a]/=primes[i]; ++r;}
                    if ((words[a][i]=r%k)) {last[a]=i; ++count;}
                }
                check(count<=1);
            }
            check(v[0]==1 && v[1]==1 && v[2]==1);
            int id[3]={0,1,2};
            std::sort(id,id+3,[&](int a,int b){return last[a]<last[b];});
            const int first=id[0],second=id[1],third=id[2];
            check(last[third]>last[second] && last[second]>=0);
            Test pair{};
            pair.weight=test.weight;
            pair.early=true;
            for (int i=0; i<n; ++i) {
                int a=words[first][i], b=words[second][i], c=words[third][i];
                pair.a.put(i,a); pair.b.put(i,b);
                test.a.put(i,(a+k-c)%k);
                test.b.put(i,(b+k-c)%k);
            }
            if (k==3 || k==5) at[last[second]].push_back(pair);
            at[last[third]].push_back(test);
        }
        check(total==(k==3 ? 80000 : k==4 ? 98 : 57000));
        search(0,{},0,true);
        std::cout<<"Exponent "<<k<<", "<<n<<" primes, "<<m<<" rows, score at least "
                 <<target<<"/"<<total<<", "<<nodes<<" nodes.\n";
    }
};

int main() {
    int k;
    std::cin>>k;
    check(k==3 || k==4 || k==5);
    if (k==3) Certificate<3>().run();
    if (k==4) Certificate<4>().run();
    if (k==5) Certificate<5>().run();
}
