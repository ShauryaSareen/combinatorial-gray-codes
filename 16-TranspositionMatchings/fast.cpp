#include <bits/stdc++.h>
using namespace std;
#include "edges.h"
#define FOR(i,m) for(int z##i=(m),i;z##i && (i=__builtin_ctz(z##i),true);z##i&=z##i-1)
signed char P[1<<24];
int leaves[13]={};
int ext[24];
int first;
bool finish(int v,int m){
  if(m==0)return v>=12 && (F[v-12]&(1<<first));
  int choices=(v<12 ? E[v]<<12 : F[v-12])&m;
  FOR(i,choices){int w=ext[i]; if(finish(w,m^(1<<i)^(1<<w)))return true;}
  return false;
}
bool all(int m,int V){
 if(!m)return finish(ext[first],V^(1<<first)^(1<<ext[first]));
 int i=__builtin_ctz(m);
 m^=1<<i;
 FOR(j,m){ext[i]=j; ext[j]=i;if(!all(m^(1<<j),V))return false;}
 return true;
}
bool solve(int a,int b){
 int m=a|(b<<12),s=__builtin_popcount(a);
 auto &v=P[m];if(v)return v>0;
 FOR(i,a) if(__builtin_popcount(E[i]&b)<2){v=-1;return false;}
 FOR(j,b) if(__builtin_popcount(F[j]&a)<2){v=-1;return false;}
 if(s>2) {
  FOR(i,a){int cnt=0; FOR(j,E[i]&b) if(solve(a^(1<<i),b^(1<<j)) && ++cnt==2){v=1;return true;}}
  FOR(j,b){int cnt=0; FOR(i,F[j]&a) if(solve(a^(1<<i),b^(1<<j)) && ++cnt==2){v=1;return true;}}
 }
 if(s<=6){first=__builtin_ctz(a); if(all(m,m)){v=1;leaves[s]++;return true;}}
 v=-1;return false;
}
int main(){int a,b,z;while(cin>>a>>b>>z){cout<<a<<" "<<b<<" "<<z<<" "<<solve(a,b)<<endl;}}
