#include <bits/stdc++.h>
using namespace std;
using U=unsigned long long; using LL=long long;
std::mt19937_64 gen(516635ULL);
unordered_map<int,U> prime;
U value(int x){
 U ans=0;
 for(int i=2;i<=x/i;i++)if(x%i==0){
  if(!prime.count(i))prime[i]=gen();
  while(x%i==0){ans+=prime[i];x/=i;}
 }
 if(x>1){if(!prime.count(x))prime[x]=gen();ans+=prime[x];}
 return ans;
}
struct Item {U s; int i,j;};
int main(int argc,char**argv){
 ios::sync_with_stdio(false);
 vector<U>A,R;int a,b,c,d;
 int limit=atoi(argv[1]);int cut=argc>2?atoi(argv[2]):0;
 while(cin>>d>>a>>b>>c){
  if(cut>0&&b>cut)continue;
  U x=value(a),y=value(b),z=value(c);
  for(U t:{x+y-2*z,x+z-2*y,y+z-2*x}){A.push_back(t);A.push_back(-t);}
  for(U r:{x-y,x-z,y-z})R.push_back(r);
  if((int)A.size()>=6*limit)break;
 }
 int n=A.size();int bits=0;
 while((1ULL<<bits)<1ULL*n*n/24)bits++;
 const int K=1<<bits;
 cerr<<n<<" labels "<<K<<" cells \n";
 vector<int> cnt(K+1);
 for(int i=0;i<n;i+=2)for(int j=i;j<n;j++)cnt[(A[i]+A[j])>>(64-bits)]++;
 int size=0;for(int i=0;i<K;i++){size+=cnt[i];cnt[i]=size;}cnt[K]=size;
 vector<Item>B(size);
 for(int i=0;i<n;i+=2)for(int j=i;j<n;j++){U u=A[i]+A[j];B[--cnt[u>>(64-bits)]]={u,i,j};}
 cerr<<size<<" precomp "<<double(clock())/CLOCKS_PER_SEC<<endl;
 unsigned long found=0;
 for(int r=0;r<(int)R.size();r++)for(int k=0;k<n;k++)for(int e:{1,-1}){
  U target=R[r]*e-A[k];int t=target>>(64-bits);
  for(int i=cnt[t];i<cnt[t+1];i++)if(B[i].s==target){
    auto [s,l,j]=B[i];
    if(l/6==r/3||j/6==r/3||k/6==r/3)continue;
    cout<<r<<" "<<e<<" "<<k<<" "<<l<<" "<<j<<'\n';found++;
  }
 }
 cerr<<"found "<<found<<" in "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
