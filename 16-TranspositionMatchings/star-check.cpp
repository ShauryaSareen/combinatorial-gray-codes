// Standalone checker of a set of candidate induction masks. No original solver imports.
#include <algorithm>
#include <array>
#include <iostream>
#include <fstream>
#include <set>
#include <vector>
#include <cassert>
using namespace std;
using Row=array<int,24>;
vector<array<int,4>> words[2];
int adj[24];
set<int> accepted;
int leaves[7];
long long external;
vector<Row> completions;
void internal(int m,Row& q){
 if(!m){completions.push_back(q);return;}
 int a=__builtin_ctz(m);
 for(int y=adj[a]&m;y;y&=(y-1)){
   int b=__builtin_ctz(y);
   q[a]=b;q[b]=a;
   internal(m-(1<<a)-(1<<b),q);
 }
}
void challenge(int m,Row& p,int first,int k){
 if(m){
   int a=__builtin_ctz(m);
   m-=1<<a;
   for(int y=m;y;y&=(y-1)){
     int b=__builtin_ctz(y);
     p[a]=b;p[b]=a;
     challenge(m-(1<<b),p,first,k);
   }
   return;
 }
 external++;
 for(auto const& q:completions){
   int r=first,h=0;
   do{r=q[p[r]];h++;}while(r!=first);
   if(h==k)return; // component containing first has 2k vertices
 }
 cerr<<"unsolved pairing"<<endl;
 exit(1);
}
int main(){
 array<int,4> p={0,1,2,3};
 do{
   int s=0;for(int i=0;i<4;i++)for(int j=0;j<i;j++) s^=(p[i]<p[j]);
   words[s].push_back(p);
 }while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<12;i++)for(int j=0;j<12;j++){
   int d=0;for(int r=0;r<4;r++)d+=words[0][i][r]!=words[1][j][r];
   if(d==2){adj[i]|=1<<(12+j);adj[12+j]|=1<<i;}
 }
 int m;
 ifstream masks("star-induction.txt");
 while(masks>>m){
   int k=__builtin_popcount(m&4095);
   assert(m>0 && m<(1<<24) && k>=2 && __builtin_popcount(m>>12)==k);
   bool success=false;
   for(int i=0;i<24;i++)if(m&(1<<i)){
     int cnt=0;
     for(int j=0;j<24;j++)if((m&adj[i])&(1<<j))
       cnt+=accepted.count(m-(1<<i)-(1<<j));
     if(cnt>=2){success=true;break;}
   }
   if(!success){
     assert(k<=6);
     leaves[k]++;
     Row q{},r{};completions.clear();internal(m,q);
     challenge(m,r,__builtin_ctz(m),k);
   }
   assert(accepted.insert(m).second);
 }
 cout<<"accepted "<<accepted.size()<<", external pairings checked "<<external<<", leaves by size";
 for(int i=2;i<=6;i++)cout<<" "<<i<<":"<<leaves[i];
 cout<<endl;
 assert(accepted.size()==1915);
}
