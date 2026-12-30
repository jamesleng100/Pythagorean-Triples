#include <bits/stdc++.h>
using namespace std;
struct Edge{
 int id; int a[3]; vector<pair<int,int>> C;
};
struct Transition{
 unsigned long long x1,x2,y1,y2;
 int out[9]; int id;
};
int n,m;vector<int> P;vector<Edge> E;map<int,int> lab;
unsigned long long visits,ct[127],usedEdges[100000],depth[127], bits[128];
int input[128],nextm[128];
vector<Transition> check[128];
inline int add(int a,int b){return ((a+b)%3)+3*(((a/3)+(b/3))%3);}
inline int mul(int a,int b){return ((a%3)*b%3)+3*(((a/3)*b)%3);}
static int values[128],newMask[128];
void search(int i,unsigned long long A,unsigned long long B,bool nonzero){
 ct[i]++;visits++;
 if(i==n){cerr<<"SAT "<<n<<" edges "<<m<<" visits "<<visits<<"\n";for(auto [p,j]:lab)cerr<<p<<" "<<values[j]<<"\n";exit(1);}
 if((visits & ((1<<24)-1))==0){cerr<<visits<<" "<<i<<" clock "<<(clock()/(double)CLOCKS_PER_SEC)<<"\n";}
 int req=nonzero?7:3;
 auto &stuff=check[i];
 for(auto &tr:stuff){
  int x=__builtin_popcountll((tr.x1&A)|(tr.x2&B))-__builtin_popcountll((tr.x1&B)|(tr.x2&A));
  int y=__builtin_popcountll((tr.y1&A)|(tr.y2&B))-__builtin_popcountll((tr.y1&B)|(tr.y2&A));
  int cond=((x+69)%3)+3*((y+69)%3);
  int m=tr.out[cond];
  if(req&m){usedEdges[tr.id]++;req&=~m; if(!req)return;}
 }
 if(req&1){values[i]=0;search(i+1,A,B,nonzero);}
 auto f=bits[i];
 if(req&2){values[i]=1;search(i+1,A|f,B,true);}
 if(req&4){values[i]=2;search(i+1,A,B|f,true);}
}
int main(int argc,char**argv){
 int Q=atoi(argv[1]); int p,x,y,z;
 while(cin>>p>>x>>y>>z){if(p>Q)break;
   Edge e={int(E.size()),{x,y,z}};
   map<int,int> K;
   for(int l=0;l<3;l++){
     int k=e.a[l];
     for(int b=2;1LL*b*b<=k;b++)while(k%b==0){k/=b;K[b]=add(K[b],l==0?1:l==1?3:8);}
     if(k>1)K[k]=add(K[k],l==0?1:l==1?3:8);
   }
   for(auto [p,h]:K)if(h){e.C.emplace_back(p,h);lab[p]=-1;}
   if(!e.C.size()){cerr<<"empty constraint "<<x<<" "<<y<<" "<<z<<"\n";return 0;}
   E.push_back(e);
 }
 n=lab.size();m=E.size();P.resize(n);
 for(int i=n-1;i>=0;i--){
  map<int,double> c;for(auto&[p,j]:lab)if(j<0)c[p]=-1e-5*p;
  for(auto&e:E){bool ok=true;for(auto [p,b]:e.C)if(lab[p]>=0)ok=false;
    if(ok)for(auto [p,b]:e.C)c[p]+=1;
  }
  int p=min_element(c.begin(),c.end(),[](auto x,auto y){return x.second<y.second;})->first;P[i]=p;lab[p]=i;
 }
 if(argc>=3){ifstream fp(argv[2]);for(int i=0;i<n;i++){fp>>P[i];assert(lab.count(P[i]));lab[P[i]]=i;}}
 for(int i=0;i<64;i++)bits[i]=1ULL<<i;
 assert(n<=63);
 for(auto&e:E){
  for(auto&[p,h]:e.C)p=lab[p];sort(e.C.begin(),e.C.end());
  Transition tr={};tr.id=e.id;
  auto [k,g]=e.C.back();
  for(int x=0;x<9;x++)for(int v=0;v<3;v++)if(add(x,mul(g,v))==0)tr.out[x]|=1<<v;
  for(auto [p,b]:e.C)if(p!=k){
    
    if(b%3==1)tr.x1|=1ULL<<p;
    if(b%3==2)tr.x2|=1ULL<<p;
    if(b/3==1)tr.y1|=1ULL<<p;
    if(b/3==2)tr.y2|=1ULL<<p;
  }
  check[k].push_back(tr);
 }
 cerr<<"n "<<n<<" m "<<m<<"\n";
 search(0,0,0,false);
 cerr<<"proof "<<visits<<"\n";
 for(int j=0;j<n;j++)cerr<<P[j]<<" "<<ct[j]<<"\n";
 for(auto&e:E)if(usedEdges[e.id])cout<<P[e.C.back().first]<<" "<<e.a[0]<<" "<<e.a[1]<<" "<<e.a[2]<<"\n";
}
