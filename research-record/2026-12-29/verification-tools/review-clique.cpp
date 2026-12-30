#include<bits/stdc++.h>
using namespace std; using U=unsigned long long;using L=__uint128_t;
struct Vertex{long long x,y;};
vector<Vertex>V; vector<vector<int>>G;
int best=1;vector<int> path;
vector<unsigned>tab;
inline bool isq(L a){if (!tab[unsigned(a%45045)])return false;if((0x213&(1<<(unsigned(a)&15)))==0)return false;L m=llroundl(sqrtl(a));return m*m==a;}
inline bool edge(Vertex x,Vertex y){
 L a=x.x*y.y,b=x.y*y.x;
 if(a==b)return false;
 if(a<b)swap(a,b);a*=a;b*=b;return isq((a+b)/2)||isq(2*a-b)||(2*b>a&&isq(2*b-a));
}
void clique(const vector<int>&I){
 if(path.size()>best){best=path.size();cerr<<"clique "<<best+1<<" 1";for(int i:path)cerr<<" "<<V[i].x<<"/"<<V[i].y;cerr<<endl;}
 for(int j=0;j<(int)I.size();j++){
  if(path.size()+I.size()-j<=best)break;
  int i=I[j];path.push_back(i);vector<int>W;
  set_intersection(I.begin()+j+1,I.end(),G[i].begin(),G[i].end(),back_inserter(W));
  clique(W);path.pop_back();
 }
}
int main(int argc,char**argv){
 int N=atoi(argv[1]),K=argc>2?atoi(argv[2]):N*2;
 tab.resize(45045);for(long long i=0;i<45045;++i)tab[i*i%45045]=1;
 set<pair<int,int>>used;
 for(int m=2;m*m<=N;++m)for(int n=m%2+1;n<m&&m*m+n*n<=N;n+=2){
 if(gcd(m,n)>1)continue;
 int x=m*m+2*m*n-n*n,y=abs(m*m-2*m*n-n*n),z=m*m+n*n;
 for(auto [u,v]:{pair{y,x},pair{y,z},pair{z,x}})if(u<=K&&used.emplace(u,v).second)V.push_back({u,v});
 }
 int d=V.size();cerr<<"vertices "<<d<<endl;G.resize(d);long long edges=0;
 for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)if(edge(V[i],V[j])){G[i].push_back(j);++edges;}
 cerr<<"edges "<<edges<<endl;
 vector<int> I(d);iota(I.begin(),I.end(),0);clique(I);
}
