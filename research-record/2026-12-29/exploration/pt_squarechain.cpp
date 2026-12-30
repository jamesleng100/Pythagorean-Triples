#include <iostream>
#include <cmath>
#include <numeric>
using L=long long;
bool sq(L x){if(x<0)return false;L s=std::llround(std::sqrt((double)x));return s*s==x;}
int main(){
for(L m=2;m<17300;m++)for(L n=1+m%2;n<m;n+=2){
L u=m*m-n*n,v=2*m*n,x=std::abs(u-v), y=u+v, z=m*m+n*n;
if((sq(2*y*y-z*z)||sq(2*x*x-z*z))&&std::gcd(m,n)==1)std::cout<<x<<" "<<z<<" "<<y<<"\n";
}
}
