// Experimental solver for characters of orders 3,4,5,6. Input format as fourth_search.
#include <bits/stdc++.h>
using namespace std;
template<int K> struct Solver {
 struct Rule {int a,b,v[K];};
 vector<vector<Rule>> rules;
 int n,m,weight=0,base=0;
 int vals[3000],assign[128];
 long long steps[128]={},limit,solutions=0,nodes=0;
 int target;bool minimize,output;
 int cost(int a,int b){
  if(K==3)return (!a&&!b)?9:(!a||!b||a==b)?4:0;
  if(K==4)return a==2||b==2||(a+2)%4==b?0:1+(!a&&!b);
  if(K==5){
    int x=min(a,K-a),y=min(b,K-b),z=min(abs(a-b),K-abs(a-b));
    if (getenv("COARSE5")) return (x+y+z==0)?139:(x+y+z==2)?94:(x+y+z==5)?0:(!x||!y||!z)?22:36;
    return (x+y+z==0)?1394:(x+y+z==2)?947:(x+y+z==5)?0:(!x||!y||!z)?223:361;
  }
  if(K==6){
    static const int c[]={2,1,-1,-2,-1,1};
    return 3+c[a]+c[b]+c[(a+K-b)%K];
  }
  return 0;
 }
 void input() {
   cin>>n>>m;assert(n<125&&m<2999);
   vector<int>p(n);
   for(int&x:p)cin>>x;
   rules.resize(n+1);
   for(int j=0;j<m;j++){
     long long a,b,c;int w;cin>>a>>b>>c>>w;
     assert(a*a+b*b==2*c*c&&a<c&&c<b&&a>0&&w>=0);
     weight+=w;
     int A[125]={},B[125]={},M[125][K][K];
     for(int i=0;i<n;i++){
       while(a%p[i]==0){a/=p[i];A[i]++;}
       while(b%p[i]==0){b/=p[i];B[i]++;}
       while(c%p[i]==0){c/=p[i];A[i]+=K-1;B[i]+=K-1;}
       A[i]%=K;B[i]%=K;
     }
     assert(a*b*c==1);
     for(int x=0;x<K;x++)for(int y=0;y<K;y++)M[n][x][y]=cost(x,y)*w;
     for(int i=n-1;i>=0;i--){
       for(int x=0;x<K;x++)for(int y=0;y<K;y++){
         M[i][x][y]=INT_MAX;
         for(int r=0;r<K;r++)
           M[i][x][y]=min(M[i][x][y],M[i+1][(x+A[i]*r)%K][(y+B[i]*r)%K]);
       }
     }
     base+=M[0][0][0];
     for(int i=0;i<n;i++)if(A[i]||B[i]){
       for(int x=0;x<K;x++)for(int y=0;y<K;y++){
         Rule r{};
         r.a=j;
         for(int l=0;l<K;l++)r.v[l]=M[i+1][(x+A[i]*l)%K][(y+B[i]*l)%K]-M[i][x][y];
         r.b=A[i]*K+B[i];
         rules[i].push_back(r);
       }
     }
   }
   fill(begin(vals),end(vals),0);
 }
 bool visit(int i,int z,bool symmetric){
   ++nodes;++steps[i];
   if(i==n){
     if(minimize)target=z;
     if(output||minimize){
       cout<<z;
       for(int j=0;j<n;j++)cout<<' '<<assign[j];
       cout<<"\n";
     }
     return ++solutions>=limit;
   }
   int d[K];
   fill(d,d+K,z);
   int bound=symmetric?K/2+1:K;
   for(int j=0;j<(int)rules[i].size();j+=K*K){
      const Rule& r=rules[i][j+vals[rules[i][j].a]];
      bool ok=false;
      for(int t=0;t<K;t++){
        d[t]+=r.v[t];
        if(t<bound&&d[t]<target)ok=true;
      }
      if(!ok)return false;
   }
   int prev=0;
   for(int t=0;t<bound;t++){
     if(d[t]>=target)continue;
     int delta=t-prev;prev=t;
     if(delta) for(int j=0;j<(int)rules[i].size();j+=K*K){
        auto r=rules[i][j];int& s=vals[r.a];
        s=(s/K+(r.b/K)*delta)%K*K+(s%K+(r.b%K)*delta)%K;
     }
     assign[i]=t;
     if(visit(i+1,d[t],symmetric&&((2*t)%K==0)))return true;
   }
   if(prev)for(int j=0;j<(int)rules[i].size();j+=K*K){
     auto r=rules[i][j];int& s=vals[r.a];
     s=(s/K+(r.b/K)*(K-prev))%K*K+(s%K+(r.b%K)*(K-prev))%K;
   }
   return false;
 }
 void run(int cut,int L){
   input();
   limit=L==0?LLONG_MAX:abs(L);minimize=L==0;output=L>0;
   target=cut;
   if(base<cut)visit(0,base,true);
   cerr<<K<<" n="<<n<<" m="<<m<<" total="<<weight<<" target="<<target<<" witnesses="<<solutions<<" nodes="<<nodes<<" t="<<double(clock())/CLOCKS_PER_SEC<<"s"<<endl;
   if(getenv("COUNTS")) {for(int j=0;j<=n;j++)cerr<<steps[j]<<" ";cerr<<endl;}
 }
};
int main(int argc,char**argv){
 int k=atoi(argv[1]),t=atoi(argv[2]),l=argc>3?atoi(argv[3]):1;
 if(k==3)Solver<3>().run(t,l);
 if(k==4)Solver<4>().run(t,l);
 if(k==5)Solver<5>().run(t,l);
 if(k==6)Solver<6>().run(t,l);
}
