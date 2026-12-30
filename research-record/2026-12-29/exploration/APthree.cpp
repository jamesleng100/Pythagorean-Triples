#include <bits/stdc++.h>
using namespace std;
using pairs=pair<int,int>;
struct Edge{
 int id; int a[3]; vector<pairs> C; int cur=0;
};
int M=3; vector<Edge> E; map<int,int> lab;
vector<int> P; vector<vector<int>> endAt;
vector<long long> ct;
int n,m;long long visits;vector<int> choices;
int lo(int a){return a%M;}
inline int add(int a,int b){return ((a+b)%M)+M*(((a/M)+(b/M))%M);}
inline int mul(int a,int b){return ((a%M)*b%M)+M*(((a/M)*b)%M);}
void search(int i,bool nonzero=false) {
 ct[i]++;visits++;
 if(i==n){cerr<<"satisfiable "<<n<<" edges "<<m<<" visits "<<visits<<"\n";for(auto [p,j]:lab)cerr<<p<<" "<<choices[j]<<"\n";exit(1);}
 if(visits%50000000==0){cerr<<visits<<" "<<i<<"\n";for(int j=0;j<=i;j++)cerr<<choices[j];cerr<<"\n";}
 int stop=nonzero?M:2;
 for(int v=0;v<stop;v++){
   bool ok=true;choices[i]=v;
   for(auto id : endAt[i]){
     auto &e=E[id];int a=0;
     for(auto [j,b]:e.C)a=add(a,mul(b,choices[j]));
     if(!a){ok=false; e.cur++;break;}
   }
   if(ok)search(i+1,nonzero||v);
 }
}
int main(int argc,char**argv){
 int Q=atoi(argv[1]); int p,x,y,z;
 int maxi=0;
 while(cin>>p>>x>>y>>z){if(p>Q)break;
   Edge e={int(E.size()),{x,y,z}};
   map<int,int> K;
   for(int l=0;l<3;l++){
     int k=e.a[l];
     for(int b=2;b*b<=k;b++)while(k%b==0){k/=b;K[b]=add(K[b],l==0?1:l==1?M:M*M-1);}
     if(k>1)K[k]=add(K[k],l==0?1:l==1?M:M*M-1);
   }
   for(auto [p,h]:K)if(h){e.C.emplace_back(p,h);lab[p]=-1;}
   if(!e.C.size()){cerr<<"empty constraint "<<x<<" "<<y<<" "<<z<<"\n";return 0;}
   E.push_back(e);
 }
 n=lab.size();m=E.size();
 for(auto &[p,j]:lab){j=P.size();P.push_back(p);}
 ct.resize(n+1);endAt.resize(n);choices.resize(n);
 for(auto&e:E){for(auto&[p,h]:e.C)p=lab[p]; endAt[e.C.back().first].push_back(e.id);}
 cerr<<"n "<<n<<" m "<<m<<"\n";
 search(0);
 cerr<<"proof "<<visits<<"\n";
 for(int j=0;j<n;j++)cerr<<P[j]<<" "<<ct[j]<<"\n";
 for(auto&e:E)if(e.cur)cout<<P[e.C.back().first]<<" "<<e.a[0]<<" "<<e.a[1]<<" "<<e.a[2]<<"\n";
}
