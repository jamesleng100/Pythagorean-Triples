#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct Triple{long long a,b,c;};
int main(int argc,char**argv){
 int M=atoi(argv[1]);int P=atoi(argv[2]);
 vector<int>lp(2*M+1,0);vector<U>log(2*M+1,0);mt19937_64 gen(55);
 for(int i=2;i<=2*M;i++){
  if(!lp[i]){
   log[i]=gen();
   for(int j=i;j<=2*M;j+=i)lp[j]=i;
  }else log[i]=log[i/lp[i]]+log[lp[i]];
 }
 vector<Triple>D;vector<U>A;
 for(int m=2;m*m<=M;m++)for(int n=1;n<m&&n*n+m*m<=M;n++){
  if((n+m)%2==0||gcd(m,n)!=1)continue;
  long long a=abs(m*m-2*m*n-n*n),b=m*m+2*m*n-n*n,c=m*m+n*n;
  if(max({lp[a],lp[b],lp[c]})>P)continue;
  for(int h=0;h<3;h++){
   D.push_back({a,b,c});
   A.push_back(log[a]+log[b]-2*log[c]);
   swap(a,b);swap(b,c);
  }
 }
 int N=D.size();cerr<<"N "<<N<<"\n";
 for(int j=0;j<N;j++)A.push_back(-A[j]);
 size_t size=1;
 while(size<4ULL*N*N)size*=2;
 vector<uint32_t>tab(size);
 for(int i=0;i<N;i++)for(int j=i;j<2*N;j++){
  if(i+N==j||j>=N&&j-N<i)continue;
  U w=A[i]+A[j];
  int p=w&(size-1);
  while(tab[p])p=(p+1)&(size-1);
  tab[p]=1+i*2*N+j;
 }
 for(int l=0;l<N;l++){
  auto [a,b,c]=D[l];U e=log[a]-log[b];
  for(int k=0;k<2*N;k++){
   for(int inv=0;inv<=1;inv++){
    U v=(inv?-e:e)-A[k];
    for(int p=v&(size-1);tab[p];p=(p+1)&(size-1)){
     int i=(tab[p]-1)/(2*N),j=(tab[p]-1)%(2*N);
     if(A[i]+A[j]!=v)continue;
     if(k%N<j%N)continue;
     cout<<"("<<a<<","<<b<<","<<c<<") "<<inv;
     for(int r:{i,j,k}){auto [x,y,z]=D[r%N];cout<<" "<<(r>=N?"-":"+")<<"("<<x<<","<<y<<","<<z<<")";}
     cout<<"\n";
    }
   }
  }
 }
}
