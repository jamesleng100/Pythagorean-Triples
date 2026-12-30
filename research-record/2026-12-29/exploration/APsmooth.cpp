#include <bits/stdc++.h>
using namespace std;
int main(int argc,char **argv){
 int N=atoi(argv[1]),P=atoi(argv[2]);
 vector<int> lpf(1.42*N+2);
 for(int p=2;p<=P;p++){
   if(lpf[p])continue;
   for(int i=p;i<lpf.size();i+=p)lpf[i]=p;
 }
 for(int j=2;j<lpf.size();j++)if(lpf[j]==0||lpf[j/lpf[j]]<0)lpf[j]=-1;
 int c=0;
 for(int m=2;m*m<=N;m++)for(int n=1+(m%2);n<m&&m*m+n*n<=N;n+=2){
  int z=m*m+n*n;
  if(lpf[z]<0)continue;
  int x=abs(m*m-2*m*n-n*n); if(lpf[x]<0)continue;
  int y=m*m+2*m*n-n*n; if(lpf[y]<0||gcd(m,n)>1)continue;
  int d=max({lpf[x],lpf[y],lpf[z]});
  cout<<d<<" "<<x<<" "<<y<<" "<<z<<"\n"; c++;
 }
 cerr<<c<<"\n";
}
