#include <bits/stdc++.h>
using namespace std;
using ll=long long;
using arr=array<int,3>;
struct Edge{ arr u,sh; };
vector<Edge> E;
vector<vector<int>> adj;
vector<int>dom,ord,seq;
vector<pair<int,int>> st;
ll ops=0, lim=400000, back=0, checks=0;
int mark[1024][1024], rotm[5][1024], values[10],nmask;
vector<int> path,solution;
int depthmax=0, flags, mode;
int rot(int t,int r){return ((t<<r)|(t>>(5-r)))&31;}
void prep(){
 for(int i=0;i<32;i++)if(__builtin_popcount(i)==2)values[nmask++]=i;
 for(int i=0;i<10;i++)for(int j=0;j<10;j++)for(int k=0;k<10;k++)
 if((values[i]|values[j]|values[k])==31)mark[1<<i][1<<j]|=1<<k;
 for(int i=1;i<1024;i++)for(int j=1;j<1024;j++){
  if(i&(i-1))mark[i][j]=mark[i&(i-1)][j]|mark[i&-i][j];
  else if(j&(j-1))mark[i][j]=mark[i][j&(j-1)]|mark[i][j&-j];
 }
 for(int r=0;r<5;r++)for(int mask=0;mask<1024;mask++){
  for(int i=0;i<10;i++)if(mask>>i&1)rotm[r][mask]|=1<<(lower_bound(values,values+10,rot(values[i],r))-values);
 }
}
struct Pt{
 int a,b,v;
 bool operator<(const Pt& t)const{return tie(v,a,b)<tie(t.v,t.a,t.b);}
};
int node(int v,int z,int &h){
 static map<Pt,int>idx;
 int a=0,b=0;h=0;
 if(z){
  auto ex=[&](int p){int j=0;while(v%p==0)v/=p,j++;return j;};
  int f=ex(5),g=z==1?0:ex(17),l=ex(31),m=ex(97);
  a=f-g+2*l;b=m+g;h=(l+(z-1)*g)%5;
 }
 int &i=idx[{a,b,v}];
 if(!i){i=idx.size();seq.push_back(v);}
 return i-1;
}
void init(int N,int z,int P){
 vector<int> sieve(N+1);for(int i=2;i<=N;i++)if(!sieve[i])for(int j=i;j<=N;j+=i)sieve[j]=i;
 vector<char> valid(N+1,true);
 for(int i=2;i<=N;i++)valid[i]=valid[i/sieve[i]] && sieve[i]<=P && (sieve[i]%8==1||sieve[i]%8==5||sieve[i]%8==7);
 set<array<int,6>> dup;
 for(int k=1;k*k<N;k++)for(int j=1+k%2;j<k;j+=2){
  int x=abs(k*k-2*k*j-j*j),y=k*k+2*k*j-j*j,t=k*k+j*j;
  if(y>N)break;if(gcd(j,k)>1||!valid[x]||!valid[y]||!valid[t])continue;
  for(int u=1;u*y<=N;u++){
   if(!valid[u])continue;
   Edge e;
   for(int i=0;i<3;i++)e.u[i]=node(u*(i==0?x:i==1?y:t),z,e.sh[i]);
   if(e.u[0]==e.u[1]&&e.u[1]==e.u[2]){
    // allow loops separately below
   }
   arr v=e.u;int m=e.sh[0];for(int&i:e.sh)i=(i+5-m)%5;
   if(!dup.insert({v[0],v[1],v[2],e.sh[0],e.sh[1],e.sh[2]}).second)continue;
   E.push_back(e);
  }
 }
 adj.resize(seq.size());dom.assign(seq.size(),1023);
 for(int k=0;k<E.size();k++)for(int j=0;j<3;j++)adj[E[k].u[j]].push_back(k);
 ord.resize(seq.size());iota(ord.begin(),ord.end(),0);
 stable_sort(ord.begin(),ord.end(),[](int a,int b){return adj[a].size()>adj[b].size();});
 cerr<<N<<" "<<seq.size()<<" "<<E.size()<<" maxdeg "<<adj[ord[0]].size()<<" "<<adj[ord[1]].size()<<endl;
}
vector<int> todo;
bool assign(int u,int w){
 auto put=[&](int i,int ma){
  st.emplace_back(i,dom[i]);dom[i]=ma;todo.push_back(i);
 };
 todo.clear();put(u,w);
 while(!todo.empty()){
  int v=todo.back();todo.pop_back();
  for(int k:adj[v]){
   ++checks;
   auto &p=E[k].u,&s=E[k].sh;
   if(!flags){
     for(int i=0;i<3;i++){
      int t=p[i];if(t==v)continue;
      int m=mark[dom[p[(i+1)%3]]][dom[p[(i+2)%3]]]&dom[t];
      if(!m)return false;
      if(m!=dom[t])put(t,m);
     }continue;
   }
   
   if(p[0]==p[1]||p[1]==p[2]||p[0]==p[2]){
    int i=(p[0]==p[1]?0:p[1]==p[2]?1:2),j=(i+1)%3,l=(i+2)%3;
    auto h=[&](int j,int t){return rotm[s[j]][t];};
    int mi=0,ml=0;
    for(int a=dom[p[i]];a;a&=a-1){
     int w=a&-a;
     int m=rotm[(5-s[l])%5][mark[h(i,w)][h(j,w)]]&(p[i]==p[l]?w:dom[p[l]]);
     if(m)mi|=w,ml|=m;
    }
    if(!mi||!ml)return false;
    if(mi!=dom[p[i]])put(p[i],mi);
    if(ml!=dom[p[l]])put(p[l],ml);
   }else{
    for(int i=0;i<3;i++){
     if(p[i]==v)continue;
     int j=(i+1)%3,l=(i+2)%3,t=p[i];
     int m=rotm[(5-s[i])%5][mark[rotm[s[j]][dom[p[j]]]][rotm[s[l]][dom[p[l]]]]]&dom[t];
     if(!m)return false;
     if(m!=dom[t])put(t,m);
    }
   }
  }
 }
 return true;
}
bool dfs(int d){
 if(++ops>lim)return false;
 if(d>depthmax)depthmax=d;
 int u=-1,best=-1;
 for(int i:ord){
  int v=dom[i],cnt=__builtin_popcount(v);if(cnt==1)continue;
  int score=adj[i].size()*100/(cnt-1);
  if(mode==1){
   int p=0;
   for(int k:adj[i]){int sum=0;for(int u:E[k].u)if(u!=i)sum+=10-__builtin_popcount(dom[u]);p+=sum;}
   score=(20*int(adj[i].size())+p*5)/(cnt-1);
  }
  if(mode==2)score=adj[i].size()*50+1000/cnt;
  if(mode==3)score=adj[i].size()*100/(cnt*cnt-1);
  
  if(score>best)u=i,best=score;
  if(!mode && best>=100*int(adj[i].size()))break;
 }
 if(u<0){solution=dom;return true;}
 int l=st.size();
 for(int a=dom[u];a;a&=a-1){
  if(d==0&&!(a&-a&(flags?3:1)))continue;
  if(!flags&&d==1&&!(a&-a&(1|2|32)))continue;
  if(assign(u,a&-a)&&dfs(d+1))return true;
  while(st.size()>l){auto [v,m]=st.back();st.pop_back();dom[v]=m;}
  if(ops>lim)return false;
  ++back;
 }
 return false;
}
int main(int argc,char**argv){
 flags=atoi(argv[2]);mode=argc>5?atoi(argv[5]):0;prep();lim=stoll(argv[3]);init(atoi(argv[1]),atoi(argv[2]),argc>4?atoi(argv[4]):atoi(argv[1]));
 bool ok=dfs(0);
 cout<<(ok?"SAT":ops>lim?"?":"UNSAT")<<" ops "<<ops<<" checks "<<checks<<" depth "<<depthmax<<" "<<(double)clock()/CLOCKS_PER_SEC<<endl;
 if(ok)for(int i=0;i<min(50,int(dom.size()));i++)cout<<seq[i]<<":"<<values[__builtin_ctz(dom[i])]<<" ";
 cout<<endl;
}
