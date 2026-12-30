#include <bits/stdc++.h>
using namespace std;
using u64=unsigned long long; 
constexpr int K=64;
vector<vector<int>> support;
vector<vector<int>> containing;
map<int,int> ix;int h[K],jpos[K];long double pow9[3000],pow3[K+1];
double levels[64][2500];
vector<int> vars,v;
int n,m;int cnt[64],val[64];
double eval(const vector<int>&p,int r){
  for(int j=0;j<n;j++){jpos[p[j]]=j;cnt[j]=0;}
  for(auto&a:support){
    int k=0;
    for(auto y:a)k=max(k,jpos[y]);cnt[k]++;
  }
  double score=0;int c=0;
  for(int j=0;j<n;j++){c+=cnt[j]; val[j]=c;score+=levels[j][c];}
  return log(score);
}
mt19937_64 gen(23);
double rand0(){return (gen()>>12)*0x1.0p-52;}
void print(const vector<int>&x){
 for(int i:x)cout<<vars[i]<<" ";cout<<endl;
}
int main(int argc,char**argv){
 int Q=atoi(argv[1]),p,x,y,z;
 while(cin>>p>>x>>y>>z){
 if(p>Q)break;
 vector<int>a;
 for(int k:{x,y,z}){for(int d=2;d*d<=k;d++)if(k%d==0){
  int h=0;while(k%d==0)k/=d,h++;
  if(h%3)a.push_back(d);}
 if(k>1)a.push_back(k);}
 support.push_back(a);for(auto i:a)ix[i]=-1;
 }
 n=ix.size();assert(n<=64);
 for(auto&[p,j]:ix)j=vars.size(),vars.push_back(p);
 for(auto&a:support)for(auto&y:a)y=ix[y];
 v.resize(n);iota(v.begin(),v.end(),0);
 cerr<<n<<" "<<support.size()<<"\n";
 for(int j=0;j<n;j++)for(int c=0;c<=support.size();c++)levels[j][c]=pow(3.,j+1)*pow(8./9,c);
 vector<int>best;double good=1e99;
 for(int s=0;s<35;s++){
  if(s%3==0)iota(v.begin(),v.end(),0);else if(s%3==1)v=best;else shuffle(v.begin(),v.end(),gen);
  double cur=eval(v,n);
  for(int a=0;a<35000;a++){
    double T=pow(.00012,double(a)/35000);
    int i=gen()%n,j=gen()%n; 
    if(gen()%3==0)j=(i+1+gen()%5)%n;
    if(i==j)continue;
    swap(v[i],v[j]);double x=eval(v,n);
    if(x<cur||rand0()<exp((cur-x)/T))cur=x;else swap(v[i],v[j]);
    if(cur<good-1e-8){
     good=cur;best=v;
    }
  }
  cerr<<s<<" "<<exp(good)<<"\n";print(best);
 }
 eval(best,n);for(int j=0;j<n;j++)cerr<<vars[best[j]]<<" "<<val[j]<<" "<<levels[j][val[j]]<<"\n";
}
