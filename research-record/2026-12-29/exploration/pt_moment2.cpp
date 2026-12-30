#include <bits/stdc++.h>
using namespace std;
using ll=long long;
struct Smooth{
 vector<bool> val;
 vector<ll> primes;
 ll top;
 void fill(int i,ll x){
    val[x>>1]=true;
    for(int j=i;j<primes.size();j++){
      ll t=x*primes[j];
      if(t>top) break;
      fill(j,t);
    }
 }
 void build(int P,int mask,ll N){
   top=N;
   val.resize(N/2+1);
   for(int p=3;1LL*p*p<=N||p<=P;p+=2){
     if(!(mask>>((p-1)%8/2)&1))continue;
     bool ok=true;
     for(int j=3;j*j<=p;j+=2)if(p%j==0){ok=false;break;}
     if(!ok)continue;
     primes.push_back(p>P?ll(p)*p:p);
   }
   sort(primes.begin(),primes.end());
   fill(0,1);
 }
};
int main(int argc,char**argv){
 ll N=atoll(argv[1]);int P=atoi(argv[2]);
 Smooth center,endpoint;
 center.build(P,5,N);
 endpoint.build(P,9,N*142/100);
 int c=0;
 for(ll m=2;m*m<=N;m++)for(ll n=1+(m%2);n<m&&m*m+n*n<=N;n+=2){
  ll z=m*m+n*n;
  if(!center.val[z>>1])continue;
  ll x=abs(m*m-2*m*n-n*n);if(!endpoint.val[x>>1])continue;
  ll y=m*m+2*m*n-n*n;if(!endpoint.val[y>>1]||gcd(m,n)>1)continue;
  int d=0;
  for(ll t:{x,y,z}){
    for(int j=3;j<=P&&t>1;j+=2)if(t%j==0){
      int e=0;
      while(t%j==0){t/=j;e++;}
      if(e%2)d=max(j,d);
    }
  }
  cout<<d<<" "<<x<<" "<<y<<" "<<z<<"\n";c++;
 }
 cerr<<c<<"\n";
}
