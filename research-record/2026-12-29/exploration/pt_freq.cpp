#include <bits/stdc++.h>
using namespace std;
using U=unsigned long long;
struct E{U a,b; int k;};
vector<vector<E>> tests;
int ans=1e9;
U mask=0,nodes=0;
int n,t;
int limit=0;
vector<pair<int,U>> found;
void go(int level,U x,int v){
 ++nodes;
 if(level==n){
  if(limit){
    if(found.size()<500000)found.emplace_back(v,x);
  }else if(v<ans){
   ans=v;mask=x;
   cerr<<"best "<<ans<<" out of "<<t<<", "<<double(clock())/CLOCKS_PER_SEC<<"s at "<<x<<endl;
  }
  return;
 }
 int d[2]={v,v};
 for(const auto&e:tests[level]){
   int z=__builtin_parityll(x&e.b);
   if(!z){
    d[__builtin_parityll(x&e.a)]+=e.k;
    if(min(d[0],d[1])>=ans)return;
   }
 }
 if(d[0]<ans)go(level+1,x,d[0]);
 if(d[1]<ans)go(level+1,x|(1ull<<level),d[1]);
}
int main(int argc,char**argv){
 cin>>n>>t;tests.resize(n);
 int base=0;
 if(argc>1){ans=limit=atoi(argv[1]);}
 for(int i=0;i<t;i++){
  U x,y,z,a,b;int k=1;cin>>x>>y>>z>>a>>b;
  if(argc>2)cin>>k;
  if(a<b)swap(a,b);
  if(!a){base+=k;continue;}
  int j=63-__builtin_clzll(a);
  if(b>>j)b^=a;
  tests[j].push_back({a,b,k});
 }
 go(0,0,base);
 cerr<<"best="<<ans<<" x="<<mask<<" nodes="<<nodes<<" time="<<double(clock())/CLOCKS_PER_SEC<<"s n="<<n<<" t="<<t<<" hits="<<found.size()<<endl;
 if(limit)for(auto [v,x]:found)cout<<v<<" "<<x<<"\n";else cout<<ans<<" "<<mask<<"\n";
}
