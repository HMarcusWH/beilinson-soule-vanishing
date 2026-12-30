// Check every raw face by the four ordered projective paths, before applying Lambda.
// No floating point, no modular comparisons. The unordered_map compares full keys.
#include <array>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <sstream>
#include <set>
#include <string>
#include <stdexcept>
#include <unordered_map>
using namespace std;
using A=array<int,5>;
void need(bool x){ if(!x) throw runtime_error("failed exact replay"); }
using Key=array<int,8>;
struct H{size_t operator()(const Key& k) const { size_t h=0; for(int a:k) h=(h*100003)^size_t(a+99);return h; }};
using Dict=unordered_map<Key,int,H>;
Key omit(const A& u,const A& v,int i){
    Key w{}; int k=0;
    for(int t=0;t<5;t++)if(t!=i){w[k++]=u[t];w[k++]=v[t];}
    return w;
}
bool zero(const Dict& d){for(auto &p:d)if(p.second)return false;return true;}
int main(){
    ifstream f("frames.tsv");string line;getline(f,line);
    long long n=0,active=0,inactive=0,bad=0;
    int j=0,J=0,m=0,B=0,expected=0,nbox=0;
    string g; A b{};
    Dict out;
    // Endpoint tally grouped by ordering and the exact surviving placeholders.
    // 0 is an original vertex, 1..5 are the five distinct auxiliary vertices.
    const int size=6*6*6*6*6;
    array<int,size> ep{};
    set<string> used;
    while(getline(f,line)){
        replace(line.begin(),line.end(),',',' ');
        istringstream r(line);r>>j>>g>>J>>m>>B; for(int& v:b)r>>v;
        need(bool(r) && popcount(unsigned(J))>=3 && j>=0 && j<6 && g.size()==5);
        need(used.insert(to_string(j)+":"+g+":"+to_string(J)).second);
        if(nbox%16==0){ep.fill(0);expected=m;}
        need(m==expected);
        A y{1,2,3,4,5};
        do{
            Dict local;
            for(int M=J;;M=(M-1)&J){
                A a{};int idx=0;
                for(int k=0;k<5;k++){
                    bool orig=M>>k&1;
                    a[k]=orig?(k+(k>=j)):(5+y[k]);
                    idx=6*idx+(orig?0:y[k]);
                }
                int w=((popcount(unsigned(J^M))%2)?-m:m);
                ++n;
                bool drop=false;
                for(int k=0;k<5;k++){
                    if((B>>k&1) && (M|(1<<k))==31){
                        drop=true;
                        for(int t=0;t<5;t++)if(t!=k)need(a[t]==b[t]);
                    }
                    int sign=(k%2)?-1:1;
                    if(J>>k&1){local[omit(a,b,k)]+=sign*w;++active;}
                    else{out[omit(a,b,k)]+=sign*w;++inactive;}
                }
                if(drop)++bad;
                // Check the full identity including the virtual corners.
                // Those absent at five originals are precisely the bad types.
                ep[idx]+=w;
                if(!M)break;
            }
            need(zero(local));
        }while(next_permutation(y.begin(),y.end()));
        ++nbox;
        if(nbox%16==0){
            int coef[6]={-6,3,-1,0,0,1};int fact[6]={1,1,2,6,24,120};
            for(int a=0;a<size;a++){
                int seen=0,num=0,tmp=a;bool ok=true;
                for(int i=0;i<5;i++){
                    int t=tmp%6;tmp/=6;
                    if(t==0)num++;
                    else{ if((seen>>t)&1)ok=false;seen|=1<<t; }
                }
                need(ep[a]==(ok?coef[num]*fact[num]*expected:0));
            }
        }
    }
    need(nbox==11520 && n==16588800 && active==62208000 && inactive==20736000);
    if(!zero(out)){cerr<<"nonzero inactive residue\n";return 3;}
    cout<<"PASS  "<<n<<" raw corners, "<<bad<<" virtual bad corners, "<<n-bad<<" actual corners\n";
    cout<<"PASS  "<<active<<" active face terms cancel inside their assigned boxes\n";
    cout<<"PASS  "<<inactive<<" inactive terms in "<<out.size()<<" exact path keys, all coefficients zero\n";
    cout<<"PASS  signed endpoint expansions for all 720 frame/permutation pairs\n";
}
