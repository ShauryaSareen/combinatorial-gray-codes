// Exhaustive labelled minimal pairs at order eight, up to the orbit of A.
// Run with g++ -std=c++17 -O3 order8.cpp -o order8 && ./order8
#ifdef NDEBUG
#error Enable assertions for this checker
#endif
#include <array>
#include <bitset>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;
using L=uint64_t;
constexpr U full=(1u<<28)-1;
int edge[8][8];
L mat[2][16384];
L rows(U m){return mat[0][m&16383] | mat[1][m>>14];}
int rank8(L R,U sel,U col){
 U basis[8]={},r=0;
 while(sel){
  int i=__builtin_ctz(sel);sel&=sel-1;
  U u=(R>>(8*i))&col;
  while(u){
   int j=__builtin_ctz(u);
   if(!basis[j]){basis[j]=u;r++;break;}
   u^=basis[j];
  }
 }
 return r;
}
int localrank(L a,L b,U s){
 U basis[24]={},r=0;
 for(U t=s;t;t&=t-1){
  int i=__builtin_ctz(t);
  U x=(a>>(8*i))&255,y=(b>>(8*i))&255;
  U u=((x^y)&s)|((x&~s)<<8)|((y&~s)<<16);
  while(u){
   int j=__builtin_ctz(u);
   if(!basis[j]){basis[j]=u;r++;break;}
   u^=basis[j];
  }
 }
 return r;
}
int main(){
 int k=0;
 for(int i=0;i<8;i++)for(int j=0;j<i;j++){
  edge[i][j]=edge[j][i]=k;
  mat[k/14][1<<(k%14)]=(1ull<<(8*i+j))|(1ull<<(8*j+i));k++;
 }
 for(auto &m:mat)for(U i=1;i<16384;i++)m[i]=m[i&(i-1)]|m[i&-i];
 // sigma maps each unordered pair to the permuted unordered pair.
 vector<array<U,28>> sigma;
 int perm[8]={0,1,2,3,4,5,6,7};
 do{
  array<U,28> s;
  for(int i=0;i<8;i++)for(int j=0;j<i;j++)
   s[edge[i][j]]=1u<<edge[perm[i]][perm[j]];
  sigma.push_back(s);
 }while(next_permutation(perm,perm+8));
 vector<bool> seen(full+1);
 L labelled=0, reps=0, pairs=0, nonsing=0;
 for(U m=0;m<=full;m++){
  if(seen[m])continue;
  L a=rows(m);
  U mult=0;
  for(const auto &s:sigma){
   U z=0;
   for(U u=m;u;u&=u-1)z|=s[__builtin_ctz(u)];
   if(!seen[z]){mult++;seen[z]=true;}
  }
  reps++;labelled+=mult;
  if(rank8(a,255,255)!=8)continue;
  nonsing+=mult;
  vector<U> avoid;
  for(U s=1;s<255;s++){
   int k=__builtin_popcount(s);
   if((k==4||k==6)&&rank8(a,s,s)==k)avoid.push_back(s);
  }
  // Disjoint edges avoid common invertible pairs of sites. Odd sets are singular.
  U freeEdges=full^m;
  for(U v=freeEdges;v;v=(v-1)&freeEdges){
   L b=rows(v);
   bool clash=false;
   for(U s:avoid)if(rank8(b,s,s)==__builtin_popcount(s)){clash=true;break;}
   if(clash||rank8(b,255,255)!=8)continue;
   for(U s=1;s<255;s++){
    int k=__builtin_popcount(s);
    assert(2*localrank(a,b,s)>=k+1);
    if(k==7)assert(2*rank8(a^b,s,s)+2>=8);
   }
   pairs+=mult;
  }
 }
 assert(reps==12346&&labelled==(1ull<<28)&&pairs>0);
 cout<<"A orbits "<<reps<<", labelled matrices "<<labelled<<", nonsingular "<<nonsing<<"\n";
 cout<<"8 labelled ordered minimal pairs "<<pairs<<"\n";
}
