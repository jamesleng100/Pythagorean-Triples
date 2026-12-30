// Enumerate primitive progressions x^2+y^2=2z^2 with prescribed
// allowed prime support and z <= bound. Read a header n m and n primes.
#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <vector>

using I = long long;
struct Factor{I p,a,b;};
std::vector<I> endpoints;
std::vector<Factor> center;
I limit, candidates=0, rows=0;
bool smooth(I u) {
    for(I p:endpoints) {
        while(u%p==0) u/=p;
        if(u==1) return true;
    }
    return u==1;
}
void search(int i,I a,I b,I z) {
    if(z!=1) {
        ++candidates;
        I x=std::abs(a*a-b*b+2*a*b);
        I y=std::abs(a*a-b*b-2*a*b);
        if(y<x)std::swap(x,y);
        if(x>0&&x<z&&smooth(x)&&smooth(y)){
            std::cout<<x<<" "<<y<<" "<<z<<"\n";
            ++rows;
        }
    }
    // Choose one factor over each split prime. Conjugate the whole
    // Gaussian product if necessary to fix the choice at the first prime.
    for(int j=i;j<(int)center.size();++j){
        auto f=center[j];
        if(z>limit/f.p) break;
        for(int sign : {1,-1}){
            if(z==1 && sign==-1)continue;
            I c=a,d=b,t=z;
            while(t<=limit/f.p){
                I e=c*f.a-sign*d*f.b;
                d=d*f.a+sign*c*f.b;
                c=e;
                t*=f.p;
                search(j+1,c,d,t);
            }
        }
    }
}
int main(int argc,char **argv) {
    if(argc!=2)return 1;
    limit=std::atoll(argv[1]);
    if(limit<=1||limit>3000000000000000000LL)return 1;
    int n,m;
    if(!(std::cin>>n>>m))return 1;
    for(int i=0;i<n;++i){
        I p;
        std::cin>>p;
        if(p<3||p>1000000000)return 1;
        if(p%8==1||p%8==7)endpoints.push_back(p);
        if(p%4==1) {
            I a=1,b=0;
            for(;a*a<p;++a){
                b=std::llround(std::sqrt(p-a*a));
                if(a*a+b*b==p) break;
            }
            if(a*a+b*b!=p)return 1;
            center.push_back({p,a,b});
        }
    }
    std::sort(center.begin(),center.end(),[](Factor x,Factor y){return x.p<y.p;});
    std::sort(endpoints.begin(),endpoints.end());
    search(0,1,0,1);
    std::cerr<<"candidates "<<candidates<<", rows "<<rows<<"\n";
}
