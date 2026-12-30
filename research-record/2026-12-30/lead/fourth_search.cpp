// Read the number of primes, number of rows, primes, then x y z weight.
// Assign exponents of i, and examine all branches costing less than target.
#include <bits/stdc++.h>
using namespace std;
struct Row{int a[40],b[40],k;};
vector<vector<Row>> T;
vector<int> v,answer;
long long nodes=0;
int bound,limit=1,sols;
bool visit(int i,int z){
 ++nodes;
 if (i==int(T.size())){
   if(sols<3){cerr<<"witness "<<z;for(int k:v)cerr<<' '<<k;cerr<<"\n";}
   return ++sols>=limit;
 }
 int e[4]={z,z,z,z};
 for(const auto&r:T[i]){
   int x=0,y=0;
   for(int j=0;j<i;j++){x+=r.a[j]*v[j];y+=r.b[j]*v[j];}
   for(int j=0;j<4;j++)if(e[j]<bound){
       int u=(x+j*r.a[i])&3,w=(y+j*r.b[i])&3;
       if(u!=2&&w!=2&&((u-w)&3)!=2)e[j]+=r.k*(1+(u==0&&w==0));
   }
   if(*min_element(e,e+4)>=bound)return false;
 }
 for(int j=0;j<4;j++)if(e[j]<bound){
    v[i]=j;
    if(visit(i+1,e[j]))return true;
 }
 return false;
}
int main(int argc,char**argv){
 bound=atoi(argv[1]);if(argc>2)limit=atoi(argv[2]);
 int n,m;cin>>n>>m;
 assert(n<=40);
 vector<int> p(n);for(auto& j:p)cin>>j;
 v.resize(n);T.resize(n);int total=0;
 for(int i=0;i<m;i++){
    long long a,b,c;int w;
    cin>>a>>b>>c>>w;assert(a*a+b*b==2*c*c&&a<c&&c<b&&a>0);
    total+=w;
    Row r{};r.k=w;int end=-1;
    for(int j=0;j<n;j++){
        while(a%p[j]==0){a/=p[j];r.a[j]++;}
        while(b%p[j]==0){b/=p[j];r.b[j]++;}
        while(c%p[j]==0){c/=p[j];r.a[j]--;r.b[j]--;}
        if((r.a[j]&=3)|(r.b[j]&=3))end=j;
    }
    assert(a*b*c==1&&end>=0);
    T[end].push_back(r);
 }
 visit(0,0);
 cout<<n<<" "<<m<<" "<<total<<" "<<bound<<" "<<sols<<" "<<nodes<<"\n";
}
