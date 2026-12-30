#include<bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 int k=atoi(argv[1]),N=1<<k;
 auto cyc=[=](int t){return ((t<<1)&(N-1))|(t>>(k-1));};
 vector<vector<int>> ok(N);
 auto mono=[=](int a,int b,int c){return ((a&b&c)|(~a&~b&~c))&(N-1);};
 for(int a=0;a<N;a++)for(int b=0;b<N;b++)if(!(a&cyc(a)&b))ok[a].push_back(b);
 vector<int> v(k,0);long long count=0;
 map<array<int,3>,int> reps;
 map<vector<int>,int> solutions;
 auto norm=[&](int j){j=(j+k)%k;return min(j,k-j);};
 vector<vector<int>> dt(k,vector<int>(k));
 for(int a=0;a<k;a++)for(int b=0;b<k;b++){
    array<int,3> key={norm(a),norm(b),norm(a-b)};sort(key.begin(),key.end());
    if(!reps.count(key))reps[key]=reps.size();
    dt[a][b]=reps[key];
 }
 for(auto &[key,idx]:reps)cerr<<key[0]<<key[1]<<key[2]<<":"<<idx<<" ";cerr<<endl;
 auto visit=[&](auto&&recurse,int index)->void{
    if(index==k){
     if(!binary_search(ok[v[k-1]].begin(),ok[v[k-1]].end(),v[0]))return;
     count++;
     vector<int> res(reps.size()+1); for(int x:v)res.back()+=__builtin_popcount(x); if(res.back()<7)return;
     for(int a=0;a<k;a++)for(int b=0;b<k;b++){
        int val=0;
        for(int j=0;j<k;j++){
          int w=(v[j]<<a|v[j]>>(k-a))&(N-1);
          val+=k-2*__builtin_popcount(w^v[(j+b)%k]);
        }
        res[dt[a][b]]+=val;
     }
     solutions[res]++;return;
    }
    for(int s:ok[v[index-1]])if(s>=v[0]){v[index]=s;recurse(recurse,index+1);}
 };
 for(int a=0;a<N;a++){v[0]=a;visit(visit,1);}
 cerr<<"count "<<count<<" types "<<solutions.size()<<endl;
 for(auto &[x,y]:solutions){
    for(int j:x)cout<<j<<" ";
    cout<<y<<endl;
 }
}
