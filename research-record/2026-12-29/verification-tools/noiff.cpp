#include <array>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cmath>
int main() {
    std::array<int,32> theta{};
    for(int a=0,x=1;a<8;++a,x=(x*5)%32) theta[x]=theta[32-x]=a;
    auto lab=[&](int64_t n) {return theta[(n>>__builtin_ctzll(n))&31];};
    constexpr int N=20000;
    std::array<std::array<int64_t,8>,8> count{};
    for(int64_t m=2;m<=N;++m)for(int64_t n=1;n<m;++n){
        int x=lab(2*m*n),y=lab(m*m-n*n),z=lab(m*m+n*n);
        ++count[(x-z+8)%8][(y-z+8)%8];
    }
    double err=0;
    for (int i=0;i<8;++i){
        for(int j=0;j<8;++j){
            double obs=count[i][j]*2./N/(N-1);
            double expected=(j==0||j==2)/24.+(i==0||i==2)/48.;
            err=std::max(err,std::abs(obs-expected));
            printf("%.5f ",obs);
        }
        puts("");
    }
    printf("max error %.6g\n",err);
}
