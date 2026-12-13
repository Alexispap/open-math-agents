// Integer evaluation of point.py for zero mean and a fixed parity of the phases.
// On input n L A mask count, then count rows kx ky kz vx vy vz.
// Coefficients v are integers in actual units (no n multiplier).
// If mask dot k is odd the entry is real, otherwise it is purely imaginary.
#include <iostream>
#include <vector>
#include <array>
#include <map>
#include <cmath>
#include <algorithm>
#include <iomanip>
#include <cassert>
using namespace std;
using Z=long long;
using W=__int128;
using Triple=array<int,3>;
using V=array<Z,3>;
using State=vector<V>;
const Z limit=Z(1)<<46;
struct Pair {int a,b,sign;};
struct Mode {int x,y,z,r,ind; bool real; vector<Pair> pairs;};
struct Grid {
    int k,m,c,mask;
    vector<Mode> modes;
    int index(int x,int y,int z) const {return c+(x*m+y)*m+z;}
    bool real(int x,int y,int z) const {return ((x*(mask&1)+y*((mask>>1)&1)+z*((mask>>2)&1))%2)!=0;}
    Grid(int k,int mask):k(k),m(2*k+1),c(m*m*m/2),mask(mask) {
        for(int x=0;x<=k;x++)for(int y=-k;y<=k;y++)for(int z=-k;z<=k;z++) {
            int ind=index(x,y,z);
            if(ind<=c)continue;
            Mode p{x,y,z,x*x+y*y+z*z,ind,real(x,y,z),{}};
            for(int i=max(-k,x-k);i<=min(k,x+k);i++)
            for(int j=max(-k,y-k);j<=min(k,y+k);j++)
            for(int l=max(-k,z-k);l<=min(k,z+k);l++) {
                int a=index(i,j,l), b=index(x-i,y-j,z-l);
                if(a!=c && b!=c)p.pairs.push_back({a,b,(real(i,j,l)&&real(x-i,y-j,z-l))?-1:1});
            }
            modes.push_back(std::move(p));
        }
    }
};
// n,L <= 4096 and k<=7. An update starts with each stored component <= 2^46.
// Sum over <=3375 terms of magnitude <=21*2^92. Including pressure projection,
// the numerator is bounded by 147*(2^106 + 2*3375*21*2^92) < 2^119.
// The 64-bit accumulation path uses <=2^22 instead of 2^46, hence <2^61.
// n>=27 makes clipping impossible below the chosen bound. Return fallback if exceeded.
template<class Acc>
Z update(const Grid &g, const State &u, State &next, Z s, Z q) {
    Z top=0;
    for(const Mode &p:g.modes){
        Acc b[3]={};
        for(auto pair:p.pairs) {
            const V &v=u[pair.a], &w=u[pair.b];
            Z dot=(p.x*v[0]+p.y*v[1]+p.z*v[2])*pair.sign;
            for(int i=0;i<3;i++)b[i]+=Acc(dot)*w[i];
        }
        W dot=p.x*W(b[0])+p.y*W(b[1])+p.z*W(b[2]);
        int xyz[3]={p.x,p.y,p.z};
        W d=W(p.r)*(s+p.r)*q;
        for(int i=0;i<3;i++){
            W y=(p.r*(W(s)*q*u[p.ind][i]+b[i])-xyz[i]*dot)/d;
            if(y>limit||y< -limit)return -1;
            top=max(top,abs(Z(y)));
            next[p.ind][i]=Z(y);
            next[2*g.c-p.ind][i]=p.real?Z(y):-Z(y);
        }
    }
    return top;
}
W energy(const State&u) {
    W a=0;
    for(const V& v:u)for(Z x:v)a+=W(x)*x;
    return a;
}
int main(){
    ios::sync_with_stdio(false);
    map<pair<int,int>, Grid> tables;
    int n,L,A,mask,count;
    while(cin>>n>>L>>A>>mask>>count) {
        assert(n>=27 && n<=4096 && L>=1 && L<=A && A<=4096 && mask>=1 && mask<=7);
        int k=1;
        while((2*k+3)*(2*k+3)*(2*k+3)<=n)++k;
        auto& g=tables.try_emplace(make_pair(k,mask),k,mask).first->second;
        State u(2*g.c+1), next(2*g.c+1);
        Z s=Z(n)*L,q=Z(n)*n*n, budget=0,top=0;
        for(int t=0;t<count;t++){
            int x,y,z;
            cin>>x>>y>>z;
            assert(abs(x)<=k && abs(y)<=k && abs(z)<=k);
            int i=g.index(x,y,z);
            assert(i>g.c && u[i]==V{});
            for(int j=0;j<3;j++){
                Z v;cin>>v;
                assert(-A<=v && v<=A);
                budget+=2*abs(v);
                assert(budget<=A);
                u[i][j]=v*q;
                u[2*g.c-i][j]=g.real(x,y,z)?v*q:-v*q;
                top=max(top,abs(u[i][j]));
            }
            assert(x*u[i][0]+y*u[i][1]+z*u[i][2]==0);
        }
        W E0=energy(u),Emax=E0;
        for(int t=0;t<n && top>=0 && top<=limit;t++) {
            top=top<=(Z(1)<<22)?update<Z>(g,u,next,s,q):update<W>(g,u,next,s,q);
            if(top<0)break;
            u.swap(next);
            Emax=max(Emax,energy(u));
        }
        if(top<0 || top>limit){cout<<"fallback"<<endl;continue;}
        Z val=0;
        for(const auto &p:g.modes)if(p.real)val+=2*u[p.ind][0];
        cout<<val<<" "<<q<<" "<<setprecision(12)<<double(energy(u))/double(E0)<<" "<<double(Emax)/double(E0)<<endl;
    }
}
