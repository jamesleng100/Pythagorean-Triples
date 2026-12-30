#include <algorithm>
#include <array>
#include <iostream>
#include <fstream>
#include <vector>
#include <numeric>
#include <cmath>
#include <cstdint>
#include <set>
#include <map>

using namespace std;
using LL=long long; using ul=unsigned long;
struct Triple { int a,b,c; };
struct Ratio {ul p,q;int n,slot;};
vector<Triple> T;
vector<Ratio> R;
constexpr int L=55;
int primes[L]={7,17,23,31,41,47,3,11,13,19,29,37,43,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269};
unsigned char sieve[L][270][270];
int perm[2][6]={{0,1,2,3,4,5},{2,1,0,5,4,3}};
array<int,L> red(const Ratio &r) {array<int,L> v;for(int j=0;j<L;j++){
 int m=primes[j],p=r.p%m,q=r.q%m;
 if(q==0){v[j]=m;continue;}
 int a=1;while((q*a)%m!=1)a++;
 v[j]=p*p*a*a%m;
}return v;}
void gen(int N){
 for(int m=2;m*m<=N;m++){
  for(int n=1+(m%2);n<m&&m*m+n*n<=N;n+=2){
   if(gcd(m,n)!=1)continue;
   int x=abs(m*m-2*m*n-n*n),y=m*m+2*m*n-n*n,z=m*m+n*n;
   T.push_back({x,y,z});
  }
 }
 sort(T.begin(),T.end(),[](auto&t,auto&u){return t.c<u.c;});
 for(int j=0;j<(int)T.size();j++){
  auto[x,y,z]=T[j];
  R.push_back({ul(x)*y,ul(z)*z,j,2});
  R.push_back({ul(x)*z,ul(y)*y,j,1});
  R.push_back({ul(y)*z,ul(x)*x,j,0});
 }
}
bool verify(int i,int j,int kind,int mask){
 const Ratio &r=R[i],t=R[j]; 
 if((r.p==t.p&&r.q==t.q&&kind)||(r.p==t.q&&r.q==t.p&&!kind))return false;
 auto[x,y,z]=T[r.n];auto[u,v,w]=T[t.n];
 cout<<r.p<<" "<<r.q<<" "<<(kind?t.q:t.p)<<" "<<(kind?t.p:t.q)<<" "<<x<<" "<<y<<" "<<z<<" "<<r.slot<<" "<<u<<" "<<v<<" "<<w<<" "<<t.slot<<" "<<kind<<" "<<mask<<"\n";
 return false;
}
int main(int argc,char**argv){
 gen(atoi(argv[1]));
 int l=R.size();cerr<<"size "<<l<<endl;
 vector<array<int,L>> A;for(auto &r:R)A.push_back(red(r)); 
 for(int j=0;j<L;j++) {
  int m=primes[j];bool square[271]={};for(int u=0;u<m;u++)square[u*u%m]=true; 
  for(int a=0;a<=m;a++)for(int b=0;b<=m;b++){
   int ans=0;for(int kind=0;kind<2;kind++){
    int p=a%m*(kind?(b!=m):b%m)%m,q=(a!=m)*(kind?b%m:(b!=m));
    int flag=square[2*(p+q)%m]+2*square[(2*q-p+m)%m]+4*square[(2*p-q+m)%m];
    ans|=flag<<(kind*3);}
    sieve[j][a][b]=ans;
  }
 }
 R.push_back({1,1,0,0});
 for(int i=0;i<l;i++){auto b=red(R[i]);int mask=7;for(int k=0;k<L&&mask;k++)mask&=sieve[k][b[k]][1];if(mask)verify(i,l,0,mask);}
 cerr<<"No more single ratios\n";
 int lim=argc>2?min(l,atoi(argv[2])):l;
 LL steps=0; for(int i=0;i<lim;i++){
  auto &a=A[i];
  unsigned char small[L][270];
  for(int k=0;k<L;k++)copy_n(sieve[k][a[k]],270,small[k]);
  for(int j=i;j<l;j++){
   const auto &b=A[j];
   int mask=63;
   for(int k=0;k<L&&mask;k++) mask &=small[k][b[k]];
   if(mask&7)verify(i,j,0,mask&7);
   if(mask>>3)verify(i,j,1,mask>>3);
   steps++;
  }
  if(i%10000==0) cerr<<i<<" after "<<steps<<" steps, clock "<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
 cerr<<"Done "<<steps<<endl;
}
