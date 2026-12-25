// Independent construction of a complete 25- or 27-bit unit-offset quotient tour.
// C++17. Binary output uses four little-endian bytes per aligned word.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <functional>
#include <unordered_map>
#include <vector>
using namespace std;

#ifndef WIDTH
#define WIDTH 25
#endif
constexpr int N=WIDTH, mask=(1<<N)-1, p=N==25?5:3, m=N/p, full=(1<<p)-1;
static_assert(N==25||N==27);
int turn(int x,int i) { return int(((uint64_t(x)<<i)|(x>>(N-i)))&mask); }
int row(int x,int r) {
    int w=0;
    for (int j=0;j<p;j++) w|=((x>>(r+m*j))&1)<<j;
    return w;
}
int put(int x,int r) {
    int w=0;
    for (int j=0;j<p;j++) w|=((x>>j)&1)<<(r+m*j);
    return w;
}
int sh(int x,int j) { return ((x<<j)|(x>>(p-j)))&full; }
int label[32],mate[32];
vector<int> labels;
struct Edge {int to,flip,shift;};
struct Cell {
    int x,dim,axes;
    vector<Edge> choices,children;
};
vector<Cell> C;
unordered_map<int,int> ids;
pair<int,int> canonical(int x) {
    int best=x,r=0;
    for(int i=1;i<N;i++) if(turn(x,i)<best) best=turn(x,i),r=i;
    return {best,r};
}
void enumerate(int r,int x,int axes) {
    if(r==m){
        if(axes && canonical(x).first==x){
            ids[x]=int(C.size());
            C.push_back({x,__builtin_popcount(axes),axes,{},{}});
        }
        return;
    }
    for(int y:labels) enumerate(r+1,x|put(y,r),axes|put(y^mate[y],r));
}
bool contains(int c,int w) { return ((C[c].x^w)&~C[c].axes)==0; }
Edge linkTo(int w,int flip) {
    int u=0;
    for(int r=0;r<m;r++) u|=put(label[row(w,r)],r);
    auto [x,s]=canonical(u);
    int id=ids.at(x);
    assert(contains(id,turn(w,s)));
    return {id,flip,s};
}
int other(Edge e,int w){return turn(w^e.flip,e.shift);}
void vertical() {
    constexpr int limit=6;
    vector<int> owner(C.size()*limit,-1),seen(C.size()*limit,-1);
    vector<Edge> chosen(owner.size());
    function<bool(int,int)> augment=[&](int i,int t) {
        int tdim=C[i].dim+1;
        int load=((p==3?2:1)*tdim-1)/(p*(m-tdim+1))+1;
        assert(load<=limit);
        for(int phase=0;phase<2;phase++) for(Edge e:C[i].choices) for(int slot=0;slot<load;slot++){
            int j=e.to*limit+slot;
            if((phase==0)!=(owner[j]<0))continue;
            if(seen[j]==t) continue;
            seen[j]=t;
            if(owner[j]<0 || augment(owner[j],t)){
                owner[j]=i;chosen[j]={i,turn(e.flip,e.shift), (N-e.shift)%N};return true;
            }
        }
        return false;
    };
    for(int i=0;i<int(C.size());i++){
        if(C[i].dim==m) continue;
        for(int r=0;r<m;r++){
            int w=row(C[i].x,r);
            if(w!=0 && w!=full) continue;
            for(int j=r;j<N;j+=m){
                Edge e=linkTo(C[i].x^(1<<j),1<<j);
                assert(C[e.to].dim==C[i].dim+1);
                C[i].choices.push_back(e);
            }
        }
        assert(augment(i,i));
    }
    for(int j=0;j<int(owner.size());j++) if(owner[j]>=0) C[j/limit].children.push_back(chosen[j]);
}
void top(int root) {
    vector<int> Q={root},seen(C.size());
    seen[root]=1;
    for(size_t h=0;h<Q.size();h++){
        int i=Q[h],x=C[i].x;
        for(int r=0;r<m;r++) for(int j=0;j<p;j++)
            for(auto [u,v]:vector<pair<int,int>>{{3,2},{1,5},{5,13}}) for(int s=0;s<2;s++){
                if(p==3&&u!=3)continue;
                int a=sh(s?u:v,j),b=sh(s?v:u,j);
                if(label[a]!=row(x,r))continue;
                Edge e=linkTo(x^put(label[a]^b,r),put(a^b,r));
                if(seen[e.to]) continue;
                seen[e.to]=1;Q.push_back(e.to);C[i].children.push_back(e);
            }
    }
    for(int i=0;i<int(C.size());i++) assert(seen[i]==(C[i].dim==m));
    fprintf(stderr,"%zu cells, %zu at top\n",C.size(),Q.size());
}
vector<int> lace(int x,int y,int bits) {
    if(!(bits&(bits-1))){assert((x^y)==bits);return {x,y};}
    int i=(x^y)&-(x^y);
    int rest=bits^i;
    int u=x^(rest&-rest);
    vector<int> a=lace(x,u,rest),b=lace(u^i,y,rest);
    a.insert(a.end(),b.begin(),b.end());return a;
}
vector<int> result;
int visits=0;
void build(int i,int x,int y,int back) {
    visits++;
    auto &D=C[i];
    assert(contains(i,x)&&contains(i,y)&&__builtin_popcount(x^y)==1);
    vector<int> path;
    vector<int> chosen;
    auto match=[&](){
        chosen.assign(path.size(),-1);
        vector<int> used(path.size(),-1);
        function<bool(int,int)> pick=[&](int c,int t){
            Edge e=D.children[c];
            for(int k=0;k+1<int(path.size());k++){
                if(used[k]==t) continue;
                int u=other(e,path[k]),v=other(e,path[k+1]);
                if(!contains(e.to,u)||!contains(e.to,v))continue;
                // Do not cut the unique attachment to a one-dimensional leaf.
                if(C[e.to].dim==2 && !C[e.to].children.empty()){
                    Edge f=C[e.to].children[0];
                    if(contains(f.to,other(f,u)) && contains(f.to,other(f,v))) continue;
                }
                used[k]=t;
                if(chosen[k]<0 || pick(chosen[k],t)){chosen[k]=c;return true;}
            }
            return false;
        };
        for(int h=0;h<int(D.children.size());h++) if(!pick(h,h)) return false;
        return true;
    };
    path=lace(x,y,D.axes);
    if(!match()){
        // In dimension three a different Hamilton path can be needed.
        assert(D.dim==3);
        path={x};
        function<bool()> search=[&](){
            if(path.back()==y)return path.size()==8&&match();
            for(int b=D.axes;b;b&=b-1){
                int w=path.back()^(b&-b);
                if(find(path.begin(),path.end(),w)!=path.end())continue;
                path.push_back(w);
                if(search())return true;
                path.pop_back();
            }
            return false;
        };
        assert(search());
    }
    for(int k=0;k<int(path.size());k++){
        result.push_back(turn(path[k],back));
        if(chosen[k]<0)continue;
        Edge e=D.children[chosen[k]];
        build(e.to,other(e,path[k]),other(e,path[k+1]),(back+N-e.shift)%N);
    }
}
int main(){
    for(auto [a,b]:vector<pair<int,int>>{{1,3},{5,7},{13,15}})
        for(int j=0;j<p;j++){
            if(p==3&&a!=1)continue;
            int u=sh(a,j),v=sh(b,j);
            label[u]=label[v]=u;mate[u]=v;mate[v]=u;
        }
    label[full]=mate[full]=full;
    for(int i=0;i<=full;i++) if(label[i]==i)labels.push_back(i);
    assert(labels.size()==(1<<(p-1))+1);
    enumerate(0,0,0);
    int start=(1<<m)-1,root=ids.at(start);
    vertical();top(root);
    build(root,start,(start<<1)+1,0);
    assert(visits==int(C.size())&&result.size()==((1<<N)-(1<<m))/N);
    for(int w:result) for(int j=0;j<4;j++) assert(putchar((w>>(8*j))&255)!=EOF);
    return fflush(stdout)==0?0:1;
}
