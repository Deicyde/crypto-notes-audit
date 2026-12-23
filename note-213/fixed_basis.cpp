// clang++ -O3 -std=c++17 fixed_basis.cpp -o fixed_basis && ./fixed_basis
// All projective multisets over F3 in ranks 1 through 4 after fixing an
// arbitrary specified basis. No orbit reduction beyond ordering and scaling.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Mask=uint64_t;
using Column=array<int,4>;
using Count=uint64_t;
Count binom[51][10]={};

struct Check {
    int n,L,N,remaining;
    vector<Column> dirs;
    vector<Mask> perm;
    vector<pair<Mask,int>> caps;
    int multiplicity[40]={}, prefix[8]={};
    Count pointFailure=0, permanentWitness=0, cutFailure=0, missing=0;
    Mask universe, standard=0;
    int pointCap;
    Check(int rank,int length):n(rank),L(length),remaining(length-rank){
        int size=1;for(int i=0;i<n;i++)size*=3;
        for(int x=1;x<size;x++){
            int a=x,first=0,w=0;
            Column v={};
            for(int& c:v){
                c=a%3; a/=3; if(c)w++; if(!first)first=c;
            }
            if(first==1){
                if(w==1)standard|=1ULL<<dirs.size();
                dirs.push_back(v);
            }
        }
        N=int(dirs.size());assert(N==(size-1)/2 && __builtin_popcountll(standard)==n);
        universe=(1ULL<<N)-1;
        for(int i=0;i<N;i++)multiplicity[i]=int((standard>>i)&1);
        pointCap=(n==1?L:L-(3*(n-1)-1));
        // Form every subspace by intersecting projective hyperplanes.
        set<Mask> spaces={universe};
        for(auto& a:dirs){
            Mask h=0;
            for(int i=0;i<N;i++){
                int dot=0;for(int j=0;j<n;j++)dot+=a[j]*dirs[i][j];
                if(dot%3==0)h|=1ULL<<i;
            }
            auto old=spaces;
            for(auto s:old)spaces.insert(s&h);
        }
        int sizes[]={0,2,6,28,212};
        assert(int(spaces.size())==sizes[n]);
        for(auto s:spaces){
            if(!s || s==universe)continue;
            int h=0,w=0;
            while(w<__builtin_popcountll(s)){w=3*w+1;h++;}
            assert(w==__builtin_popcountll(s));
            int maximum=L-(3*(n-h)-1);
            if(h==1){assert(maximum==pointCap);continue;}
            caps.emplace_back(s,maximum-__builtin_popcountll(standard&s));
        }
        // For each sorted (n-1)-tuple, store every possible last
        // column giving a nonzero n x n permanent modulo 3.
        int lengthPerm=1;for(int j=1;j<n;j++)lengthPerm*=N;
        perm.resize(lengthPerm);
        precompute(0,0,0);
    }

    void precompute(int depth,int minimum,int code){
        for(int x=minimum;x<N;x++){
            prefix[depth]=x;
            if(depth+1<n){precompute(depth+1,x,code*N+x);continue;}
            int dp[16]={1}; // Assign columns successively to the unoccupied rows.
            for(int s=0;s<(1<<n)-1;s++){
                auto &v=dirs[prefix[__builtin_popcount(s)]];
                for(int j=0;j<n;j++)if(!(s>>j&1))dp[s|(1<<j)]+=dp[s]*v[j];
            }
            if(dp[(1<<n)-1]%3)perm[code]|=1ULL<<x;
        }
    }

    void search(int depth,Mask good){
        if(depth==remaining){
            for(auto [S,cap]:caps){
                int count=0;
                for(int i=0;i<depth;i++)count+=int((S>>prefix[i])&1);
                if(count>cap){cutFailure++;return;}
            }
            missing++;
            return;
        }
        for(int x=depth?prefix[depth-1]:0;x<N;x++){
            int rem=remaining-depth-1;
            Count ways=binom[N-x+rem-1][rem];
            if(multiplicity[x]>=pointCap){pointFailure+=ways;continue;}
            if((good>>x)&1){permanentWitness+=ways;continue;}
            Mask extended=good;
            // All (n-1)-tuples of previous extra positions that use x as
            // their last member, including repeated projective directions.
            if(n==2)extended|=perm[x];
            if(n==3)for(int i=0;i<depth;i++)extended|=perm[prefix[i]*N+x];
            if(n==4)for(int i=0;i<depth;i++)for(int j=i+1;j<depth;j++)
                extended|=perm[(prefix[i]*N+prefix[j])*N+x];
            prefix[depth]=x;multiplicity[x]++;
            search(depth+1,extended);
            multiplicity[x]--;
        }
    }

    void run(){
        search(0,n==1?perm[0]:0);
        Count all=pointFailure+permanentWitness+cutFailure+missing;
        assert(all==binom[N+remaining-1][remaining]);
        cout<<"n="<<n<<" size="<<L<<" extras="<<remaining<<" total="<<all
            <<" point_limit="<<pointFailure<<" permanent_found="<<permanentWitness
            <<" other_limit="<<cutFailure<<" eligible_missing="<<missing<<"\n";
        if(L>=3*n-1)assert(!missing);else assert(missing);
    }
};
int main(){
    for(int i=0;i<=50;i++){
        binom[i][0]=1;
        if(i)for(int j=1;j<10;j++)binom[i][j]=binom[i-1][j]+binom[i-1][j-1];
    }
    for(int n=1;n<=4;n++)for(int d:{-2,-1,0})Check(n,3*n+d).run();
}
