// Independent integer evaluation of (7.7) and (7.8) for the checked table stream.
// Inputs come from verify_tables.py, including the bounds on intermediate sums.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
using U = uint64_t;
using Wide = unsigned __int128;
using Digit = uint32_t;
constexpr int X=192, N=2*X+1, S=82, K=14, M=11;
using Row=U[N];
using Law=Digit[2*S+1][M][N];
static Law p;
static Digit d[N];
static vector<pair<int,U>> w[2*N-1];
static U label[6*X+1][4];
static int kind[4][M][M], out[K], mask[K];
static Row pin[2][N], view[K][N];

static U scaled(U a, U b) { return Wide(a)*b >> 63; }

// For fixed h=i+j, the two pinned contributions depend on the totals alone.
// Round the label product first, before applying the noise factor.
static void pins() {
    for (int h=0;h<2*N-1;h++) {
        U mass=0;
        for (int i=max(0,h-N+1);i<=min(h,N-1);i++) mass+=U(d[i])*d[h-i];
        for (int y=0;y<N;y++) for (int l=0;l<2;l++) {
            U a=scaled(mass,label[h+y][3*l]);
            for (auto [x,b]:w[h]) pin[l][y][x]+=scaled(a,b);
        }
    }
}

// For fixed s=i+j+y (in centered coordinates), the two unpinned inputs
// both use the same slice of p. Compute each unordered message pair once.
static void slice(int s) {
    int lo[M],hi[M];
    auto &law=p[s+S];
    for (int m=0;m<M;m++) {
        int i=0,j=N-1;
        while (i<N && !law[m][i]) ++i;
        while (j>=i && !law[m][j]) --j;
        lo[m]=i; hi[m]=j;
    }
    // Indexed by h-(X+s), which equals N-1-y.
    U group[2][K][N]={};
    for (int a=0;a<M;a++) for (int b=a;b<M;b++) {
        Row coeff={};
        for (int i=lo[a];i<=hi[a];i++) {
            U f=U(law[a][i])*(a==b?1:2);
            if (!f) continue;
            int origin=X+s-i;
            int start=max(lo[b],origin),stop=min(hi[b],origin+N-1);
            for (int j=start;j<=stop;j++) coeff[j-origin]+=f*law[b][j];
        }
        for (int l=0;l<2;l++) {
            auto &to=group[l][kind[l+1][a][b]];
            for (int r=0;r<N;r++) to[r]+=coeff[r];
        }
    }
    auto &chance=label[3*X+s];
    for (int r=0;r<N;r++) {
        const auto &weights=w[X+s+r];
        for (int k=0;k<K;k++) {
            U a=scaled(group[0][k][r],chance[1])+scaled(group[1][k][r],chance[2]);
            if (a) for (auto [x,b]:weights) view[k][N-1-r][x]+=scaled(a,b);
        }
    }
}

static void advance() {
    for (int s=-S;s<=S;s++) for (int x=0;x<N;x++) {
        U ticks[M]={};
        for (auto [y,f]:w[3*X+s-x]) {
            for (int k=0;k<K;k++) ticks[out[k]]+=scaled(view[k][y][x],f);
        }
        U tail=0, used=0;
        for (int m=M-1;m>0;m--) {
            tail+=ticks[m];
            U want=min<U>(d[x],tail>>35);
            assert(used<=want);
            p[s+S][m][x]=Digit(want-used);
            used=want;
        }
        p[s+S][0][x]=Digit(d[x]-used);
    }
}

static void report() {
    Wide one=0, both=0;
    for (int a=0;a<K;a++) for (int b=0;b<K;b++) if ((mask[a]>>out[b])&1) {
        Wide mass=0;
        for (int x=0;x<N;x++) for (int y=0;y<N;y++)
            mass+=(Wide(view[a][y][x])*view[b][x][y])>>64;
        one+=mass;
        if ((mask[b]>>out[a])&1) both+=mass;
    }
    cout << U(one>>14) << " " << U(both>>14) << endl;
}

int main() {
    for (auto &v:d) cin>>v;
    for (auto &band:w) {
        int base; cin>>base;
        for (int j=0;j<21;j++) {
            U f; cin>>f;
            int x=X+base+j;
            if (x>=0 && x<N && f) band.emplace_back(x,f);
        }
    }
    for (auto &row:label) for (auto &v:row) cin>>v;
    for (int k=0;k<K;k++) {
        cin>>out[k]>>mask[k];
        assert(0<=out[k] && out[k]<M);
    }
    for (auto &l:kind) for (auto &a:l) for (int &v:a) {cin>>v; assert(v>=0 && v<K);}
    assert(cin);
    for (auto &law:p) copy(d,d+N,law[0]);
    pins();
    for (int r=0;r<=240;r++) {
        for (int k=0;k<K;k++) for (int y=0;y<N;y++) {
            if (k==kind[0][0][0]) copy(pin[0][y],pin[0][y]+N,view[k][y]);
            else if (k==kind[3][0][0]) copy(pin[1][y],pin[1][y]+N,view[k][y]);
            else fill_n(view[k][y],N,0);
        }
        for (int s=-S;s<=S;s++) slice(s);
        if (r==240) report();
        else advance();
    }
}
