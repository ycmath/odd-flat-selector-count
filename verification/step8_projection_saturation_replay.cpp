#include <bits/stdc++.h>
using namespace std; using U64=uint64_t;
const int E=6,BOT=7,TOP=8; unsigned char Ptab[9], Mtab[9][9], Jtab[9][9]; int Lcur;
inline unsigned char getv(U64 k,int i){ return (k>>(4*i)) & 15; }
U64 packReps(const vector<array<unsigned char,3>>& reps,int var){ U64 k=0; for(size_t i=0;i<reps.size();++i) k |= (U64)reps[i][var] << (4*i); return k; }
U64 opP(U64 f){ U64 h=0; for(int i=0;i<Lcur;i++) h |= (U64)Ptab[getv(f,i)] << (4*i); return h; }
U64 op2(U64 f,U64 g,unsigned char tab[9][9]){ U64 h=0; for(int i=0;i<Lcur;i++) h |= (U64)tab[getv(f,i)][getv(g,i)] << (4*i); return h; }
vector<U64> closure(const vector<array<unsigned char,3>>& reps){
    Lcur=(int)reps.size(); vector<U64> clone,front; unordered_set<U64> seen; seen.reserve(1<<20);
    for(int v=0; v<3; ++v){ U64 k=packReps(reps,v); if(seen.insert(k).second){ clone.push_back(k); front.push_back(k); } }
    while(!front.empty()){
        vector<U64> nw; int curN=(int)clone.size();
        for(U64 f:front){ U64 h=opP(f); if(seen.insert(h).second){ clone.push_back(h); nw.push_back(h); } }
        for(U64 f:front){
            for(int gi=0; gi<curN; ++gi){
                U64 h=op2(f,clone[gi],Mtab); if(seen.insert(h).second){ clone.push_back(h); nw.push_back(h); }
                U64 h2=op2(f,clone[gi],Jtab); if(seen.insert(h2).second){ clone.push_back(h2); nw.push_back(h2); }
            }
        }
        front.swap(nw);
    }
    return clone;
}
bool rvalued(U64 k){ for(int i=0;i<Lcur;i++) if(getv(k,i)>E) return false; return true; }
vector<int> Avals={E,0,1}; vector<int> SA={E,0,1}; vector<int> Xv={E,0,1,2,3};
map<string,array<unsigned char,3>> B = {
    {"B3S",{0,0,E}}, {"B3A",{0,1,E}}, {"B3X",{0,2,E}},
    {"B2S",{0,E,0}}, {"B2A",{0,E,1}}, {"B2X",{0,E,2}},
    {"B1S",{E,0,0}}, {"B1A",{E,0,1}}, {"B1X",{E,0,2}}
};
int fixedCoord(const string& n){ return n[1]-'1'; }
void genexp(const vector<string>& names,int idx,array<unsigned char,3>& A,U64 cur,set<U64>& out){
    if(idx==(int)names.size()){ out.insert(cur); return; }
    string n=names[idx]; int fc=fixedCoord(n); vector<int> vals;
    if(n.back()=='X') vals=(A[fc]!=E ? vector<int>{E}: Xv); // Step 3 BX forcing
    else vals=(A[fc]!=E ? vector<int>{E}: SA);              // Step 1 binary minor relation
    int pos=3+idx;
    for(int v: vals) genexp(names,idx+1,A, cur | ((U64)v << (4*pos)), out);
}
set<U64> expected_step3_projection(const vector<string>& names){
    set<U64> out; array<unsigned char,3> A;
    for(int a0:Avals) for(int a1:Avals) for(int a2:Avals){
        if((a0!=E)+(a1!=E)+(a2!=E)>1) continue; // Step 2 e-slice A-sparsity
        A={(unsigned char)a0,(unsigned char)a1,(unsigned char)a2};
        U64 cur=(U64)a0 | ((U64)a1<<4) | ((U64)a2<<8);
        genexp(names,0,A,cur,out);
    }
    return out;
}
string val_label(int v){ if(v==E)return "e"; if(v==0)return "+"; if(v==1)return "-"; if(v==2)return "+2"; if(v==3)return "-2"; if(v==BOT)return "bot"; if(v==TOP)return "top"; return "?"; }
string labs(U64 k,int L){ string o; for(int i=0;i<L;i++){ if(i)o+="/"; o+=val_label(getv(k,i)); } return o; }
struct ProbeResult{ size_t cloneN, allowedN, expectedN, missingN, extraN; };
ProbeResult probe(const vector<string>& names, bool dump=false){
    vector<array<unsigned char,3>> reps={{0,E,E},{E,0,E},{E,E,0}};
    for(auto &n:names) reps.push_back(B[n]);
    auto clone=closure(reps);
    set<U64> allowed; for(U64 k:clone) if(rvalued(k)) allowed.insert(k);
    auto exp=expected_step3_projection(names);
    vector<U64> miss,extra; for(U64 k:exp) if(!allowed.count(k)) miss.push_back(k); for(U64 k:allowed) if(!exp.count(k)) extra.push_back(k);
    if(dump){
        cout << "PROBE names="; for(auto &n:names) cout << n << ",";
        cout << " L=" << reps.size() << " clone=" << clone.size() << " R=" << allowed.size() << " expected=" << exp.size() << " missing=" << miss.size() << " extra=" << extra.size() << "\n";
        for(int i=0;i<min<int>(10,miss.size());++i) cout << "  missing " << labs(miss[i],reps.size()) << "\n";
        for(int i=0;i<min<int>(10,extra.size());++i) cout << "  extra " << labs(extra[i],reps.size()) << "\n";
    }
    return {clone.size(), allowed.size(), exp.size(), miss.size(), extra.size()};
}
set<string> local_blocks_for_coord(int coord){
    string prefix="B"+to_string(coord+1);
    vector<string> names={prefix+"S",prefix+"A",prefix+"X"};
    vector<array<unsigned char,3>> reps={{0,E,E},{E,0,E},{E,E,0}};
    for(auto &n:names) reps.push_back(B[n]);
    auto clone=closure(reps);
    set<string> blocks;
    for(U64 k:clone){
        if(!rvalued(k)) continue;
        int Ai=getv(k,coord);
        int BS=getv(k,3), BA=getv(k,4), BX=getv(k,5);
        string s=val_label(Ai)+"/"+val_label(BS)+"/"+val_label(BA)+"/"+val_label(BX);
        blocks.insert(s);
    }
    return blocks;
}
int main(){
    for(int x=0;x<9;x++) Ptab[x]=(x==BOT||x==TOP||x==E)?x:(x^1);
    for(int x=0;x<9;x++) for(int y=0;y<9;y++){
        int m,j;
        if(x==y) m=j=x;
        else{
            if(x==BOT||y==BOT)m=BOT; else if(x==TOP)m=y; else if(y==TOP)m=x; else m=BOT;
            if(x==TOP||y==TOP)j=TOP; else if(x==BOT)j=y; else if(y==BOT)j=x; else j=TOP;
        }
        Mtab[x][y]=m; Jtab[x][y]=j;
    }
    vector<string> keys={"B3S","B3A","B3X","B2S","B2A","B2X","B1S","B1A","B1X"};
    cout << "STEP8_REPLAY_OF_STEP4_LOW_PROJECTION_SATURATION\n";
    cout << "carrier=M_with_one_fixed_point_e_and_three_nonfixed_P_orbits\n";
    cout << "cells=A1,A2,A3 plus selected B_iS/B_iA/B_iX\n";
    bool pass=true;
    for(int r=1;r<=3;r++){
        long total=0,bad=0; size_t maxClone=0,maxAllowed=0,maxExpected=0;
        vector<int> mask(keys.size(),0); fill(mask.begin(),mask.begin()+r,1); sort(mask.begin(),mask.end(),greater<int>());
        do{
            vector<string> names; for(int i=0;i<(int)keys.size();++i) if(mask[i]) names.push_back(keys[i]);
            auto pr=probe(names,false); total++;
            maxClone=max(maxClone,pr.cloneN); maxAllowed=max(maxAllowed,pr.allowedN); maxExpected=max(maxExpected,pr.expectedN);
            if(pr.missingN || pr.extraN){ bad++; pass=false; cout << "BAD subset_size="<<r<<" names="; for(auto&n:names)cout<<n<<","; cout << " missing="<<pr.missingN<<" extra="<<pr.extraN<<"\n"; }
        } while(prev_permutation(mask.begin(),mask.end()));
        cout << "subset_size="<<r<<" total="<<total<<" bad="<<bad<<" max_clone="<<maxClone<<" max_R="<<maxAllowed<<" max_expected="<<maxExpected<<"\n";
    }
    cout << "LOCAL_BLOCK_PROJECTIONS\n";
    for(int coord=0;coord<3;coord++){
        auto blocks=local_blocks_for_coord(coord);
        cout << "coord="<<(coord+1)<<" local_step3_blocks_seen="<<blocks.size()<<" expected=47\n";
        if(blocks.size()!=47) pass=false;
    }
    cout << "status=" << (pass?"PASS":"FAIL") << "\n";
    return pass?0:1;
}
