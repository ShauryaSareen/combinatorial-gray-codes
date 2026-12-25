// Standalone word-by-word checker. Takes n as argv[1], a seed block on stdin.
// Accepts arbitrary representatives and does not use the generator's cell labels.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
static void require(bool ok, const char* msg){
    if(!ok){std::fprintf(stderr,"Rejected: %s\n",msg);std::exit(1);}
}
int main(int argc, char** argv){
    require(argc==2,"supply 25 or 27");
    const int n=std::atoi(argv[1]);
    require(n==25||n==27,"unsupported length");
    const int m=n==25?5:9, cap=1<<n, P=cap-(1<<m), D=P/n;
    require(P==D*n,"length");
    std::vector<int> block(D);
    for(int& x:block){
        uint32_t word=0;
        for(unsigned k=0;k<4;k++){
            int u=std::getchar();
            require(u!=EOF,"short input");
            word|=uint32_t(u)<<(8*k);
        }
        require(word<uint32_t(cap),"high bits");
        x=int(word);
    }
    require(std::getchar()==EOF&&!std::ferror(stdin),"trailing data or read error");
    std::vector<unsigned char> used(cap/8),track(P);
    // Directly read the requested single track from bit zero of every copy.
    for(int j=0;j<n;j++){
        int b=(n-j)%n;
        for(int t=0;t<D;t++)track[j*D+t]=(block[t]>>b)&1;
    }
    int prev=0;
    for(int t=0;t<P;t++){
        const int i=t%D;
        int x=block[i];
        if(t>=D)x=(x*2)%cap+x/(cap/2);
        block[i]=x;
        if(t==0)prev=block[D-1]/2+(block[D-1]%2)*(cap/2);
        const int d=x^prev;
        require(d!=0&&(d&(d-1))==0,"adjacency including closure");
        prev=x;
        const unsigned char bit=1u<<(x%8);
        require(!(used[x/8]&bit),"duplicate word or short orbit");
        used[x/8]|=bit;
        int read=t;
        for(int j=0;j<n;j++){
            require(((x>>j)&1)==track[read],"column shift");
            read-=D;
            if(read<0)read+=P;
        }
    }
    for(int u=0;u<(1<<m);u++){
        int fixed=0;
        for(int j=0;j<n;j+=m)fixed+=u<<j;
        require(!(used[fixed/8]&(1u<<(fixed%8))),"visited periodic word");
    }
    std::printf("n=%d D=%d P=%d offset=1. All rows distinct, cyclic adjacency and all column shifts checked. Exactly %d omitted words.\n",n,D,P,1<<m);
}
