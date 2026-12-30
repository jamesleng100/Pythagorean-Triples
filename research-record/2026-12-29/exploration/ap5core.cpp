#include <array>
#include <vector>
#include <iostream>
#include <cstdint>
#include <algorithm>
#include <map>
#include <string>
#include <cassert>
#include <ctime>
#include <tuple>
using namespace std;
constexpr int Q=1024, Full=1023;
int patterns[10], shifts[5][Q], support[Q][Q];
using Triple=array<int,3>;
struct Arc{
 int u,v,du,dv;
 int unary;
};
vector<vector<Arc>> adj;
vector<int> order, degrees;
int64_t nodes=0,bound=10000000;
int mode=0, seed=0, depthmax=0;
int bits(int i) {return __builtin_popcount(i);}
int shift(int v, int t){return ((v<<t)|(v>>(5-t)))&31;}
void init(){
 int n=0;
 for(int i=0;i<32;i++)if(bits(i)==2)patterns[n++]=i;
 for(int v=1;v<Q;v++)for(int i=0;i<10;i++)if(v>>i&1)
  for(int d=0;d<5;d++)for(int j=0;j<10;j++)if(shift(patterns[i],d)==patterns[j])shifts[d][v]|=1<<j;
 for(int i=0;i<10;i++)for(int j=0;j<10;j++)for(int k=0;k<10;k++)if((patterns[i]|patterns[j]|patterns[k])==31)
  support[1<<i][1<<j]|=1<<k;
 for(int u=1;u<Q;u++)for(int v=1;v<Q;v++){
  if(bits(u)>1) support[u][v]=support[u&(u-1)][v] | support[u&-u][v];
  else if(bits(v)>1) support[u][v]=support[u][v&(v-1)]|support[u][v&-v];
 }
}
map<int,int> indexer;
int cap=0;
void prepare(const vector<Triple>&T,int z){
 indexer.clear();
 adj.clear();order.clear();degrees.clear();
 map<int,int> heights;
 for(auto t:T){
  assert(t[0]>0&&t[0]<t[2]&&t[2]<t[1]&&1LL*t[0]*t[0]+1LL*t[1]*t[1]==2LL*t[2]*t[2]);
  Triple v{},s{};
  for(int i=0;i<3;i++){
   int a=t[i];if(z)while(a%31==0){a=a/31*25;s[i]++;}
   heights[a]=max(heights[a],s[i]);
   if(!indexer.count(a)){
    int b=indexer.size();
    indexer[a]=b;adj.emplace_back();order.push_back(b);degrees.push_back(0);
   }
   v[i]=indexer[a];
  }
  for(int i=0;i<3;i++){
   int j=(i+1)%3,k=(i+2)%3;
   degrees[v[i]]++;
   // when v[i] changes update v[j] and v[k].
   if(v[i]!=v[j]&&v[i]!=v[k]&&v[j]!=v[k]){
    for(int q=0;q<2;q++){
     adj[v[i]].push_back({v[j],v[k],(s[j]+5-s[i])%5,(s[k]+5-s[i])%5,0});
     swap(j,k);
    }
   }else if(v[i]==v[j]){
    assert(v[k]!=v[i]);
    adj[v[i]].push_back({v[i],v[k],(s[j]+5-s[i])%5,(s[k]+5-s[i])%5,1});
    adj[v[k]].push_back({v[i],v[i],(s[i]+5-s[k])%5,(s[j]+5-s[k])%5,2});
   }
  }
 }
 cap=0;for(auto [v,w]:heights)cap+=3+w;
 stable_sort(order.begin(),order.end(),[](int a,int b){return degrees[a]>degrees[b];});
}
vector<int> stackvec;
bool propagate(vector<int>&dom,int start,int label){
 dom[start]=label;stackvec.clear();stackvec.push_back(start);
 while(!stackvec.empty()){
  int u=stackvec.back();stackvec.pop_back();
  for(Arc e:adj[u]){
   int old=dom[e.v],m=0;
   if(e.unary==0){
    m=old & shifts[(5-e.dv)%5][support[dom[u]][shifts[e.du][dom[e.u]]]];
   }else if(e.unary==1){
    for(int v=dom[u];v;v&=v-1)m|=support[v&-v][shifts[e.du][v&-v]];
    m=old & shifts[(5-e.dv)%5][m];
   }else{
    for(int v=old;v;v&=v-1)
      if(support[shifts[e.du][v&-v]][shifts[e.dv][v&-v]]&dom[u])m|=v&-v;
   }
   if(!m)return false;
   if(old!=m){
    dom[e.v]=m;stackvec.push_back(e.v);
   }
  }
 }
 return true;
}
bool attempt(const vector<int>&dom,int depth){
 if(++nodes>bound)return false;
 depthmax=max(depthmax,depth);
 int j=-1,score=-1;
 for(int k:order){
  int d=bits(dom[k]);if(d==1)continue;
  int a=degrees[k],w=0;
  if(mode==0)w=a*100/(d-1);
  if(mode==1)w=a*100+600/d;
  if(mode==2)w=(a*a)*100/(d-1);
  if(mode==3)w=a*100+1800/d;
  if(mode==4)w=a*a*a*100/(d-1);
  if(mode==5)w=a*100+8000/d;
  if(mode==6){
   int links=0;for(auto e:adj[k])if(dom[e.u]!=Full)links++;
   w=a*5+links*2+100/d;
  }
  if(mode==7)w=a*10+1000/d;
  if(mode==8)w=a*10+20*(10-d);
  if(mode==9)w=a*3+10*(10-d);
  if(w>score)score=w,j=k;
 }
 if(j<0)return true;
 for(int a=dom[j];a;a&=a-1){
  if(!depth&&!(a&-a&3))continue;
  vector<int>s=dom;
  if(propagate(s,j,a&-a)&&attempt(s,depth+1))return true;
  if(nodes>bound)return false;
 }
 return false;
}
int main(int argc,char**argv){
 init();
 vector<Triple>A;Triple t;
 while(cin>>t[0]>>t[1]>>t[2])A.push_back(t);
 prepare(A,argc>3?stoi(argv[3]):1);
 if(argc>1)mode=stoi(argv[1]);
 if(argc>2)bound=stoll(argv[2]);
 bool sat=attempt(vector<int>(adj.size(),Full),0);
 cout<<(sat?"SAT":nodes>bound?"?":"UNSAT")<<" "<<A.size()<<" "<<adj.size()<<" "<<cap<<" "<<nodes<<" "<<depthmax<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
