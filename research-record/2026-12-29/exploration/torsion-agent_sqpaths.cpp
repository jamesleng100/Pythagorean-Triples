#include<bits/stdc++.h>
using namespace std;
using u64 = unsigned long long;
using u128 = unsigned __int128;
bool issq(u128 t){
 if ((t&3)>1 || ((t&7)==5))return false;
 u64 k=llroundl(sqrtl((long double)t));return t==(u128)k*k;
}
int main(int argc,char**argv){
 int N=atoi(argv[1]); bool single=atoi(argv[2]);
 using Row = array<long long,3>;
 vector<Row>T;
 for(int m=2;m*m<=N;m++)
 for(int n=1;n<m&&m*m+n*n<=N;n++){
  if((m+n)%2==0||gcd(m,n)!=1)continue;
  long long x=m*m+2*m*n-n*n,y=abs(m*m-2*m*n-n*n),z=m*m+n*n;
  T.push_back({x,y,z});
 }
 struct R{u64 a,b; Row t;};
 vector<R>r;
 for(auto t:T){
  for(int i=0;i<3;i++){
   auto [x,y,z]=t;
   r.push_back({(u64)(x*y),(u64)(z*z),t});
   rotate(t.begin(),t.begin()+1,t.end());
  }
 }
 cerr<<"n "<<T.size()<<"\n";
 auto test=[&](u64 a,u64 b){
  if(a==b)return false;
  u128 x=(u128)a*a,y=(u128)b*b;
  if(x<y)swap(x,y);
  return issq((x+y)/2)||issq(2*x-y)||(2*y>x&&issq(2*y-x));
 };
 for(auto [a,b,t]:r){
  if(test(a,b)){cout<<a<<"/"<<b<<" from "<<t[0]<<" "<<t[1]<<" "<<t[2]<<" is single\n";return 0;}
 }
 if(single)return 0;
 for(int i=0;i<int(r.size());i++) {
  auto [a,b,t]=r[i];
  for(int j=0;j<=i;j++){
   auto [c,d,u]=r[j];
   if(test(a*c,b*d)||test(a*d,b*c)){
    cout<<a<<"/"<<b<<" from "<<t[0]<<" "<<t[1]<<" "<<t[2]<< " and "<<c<<"/"<<d<<" from "<<u[0]<<" "<<u[1]<<" "<<u[2]<<"\n";return 0;}
  }
 }
}
