#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Mask=uint64_t;
int m, n, lower; uint64_t total, impossible, burnable; vector<int> paths; vector<pair<int,Mask>> witness;
int mincount(int x, Mask mask) {
    int s=0,k=0;
    while(mask){int j=63-__builtin_clzll(mask);mask^=Mask(1)<<j;s+=2*j+1;++k;if(s>=x && k%2==x%2)return k;}
    return 1000;
}
bool solve(Mask mask, const vector<int>& bins);
bool choose(Mask avail, Mask chosen, int k, int target, Mask original, const vector<int>& rest) {
    if(k==0){if(target!=0 || !solve(original^chosen,rest))return false; int sum=0;for(int j=0;j<m;++j)if(chosen>>j&1)sum+=2*j+1;witness.emplace_back(sum,chosen);return true;}
    if(target<=0 || __builtin_popcountll(avail)<k || (target&1)!=(k&1))return false;
    int low=0,high=0;Mask t=avail;
    for(int i=0;i<k;++i){int j=__builtin_ctzll(t);low+=2*j+1;t&=t-1;}
    t=avail;for(int i=0;i<k;++i){int j=63-__builtin_clzll(t);high+=2*j+1;t^=Mask(1)<<j;}
    if(target<low || target>high)return false;
    while(avail){int j=63-__builtin_clzll(avail);Mask b=Mask(1)<<j;avail^=b;
        if(2*j+1<=target && choose(avail,chosen|b,k-1,target-(2*j+1),original,rest))return true;
        if(__builtin_popcountll(avail)<k)break;}
    return false;
}
bool solve(Mask mask,const vector<int>& bins){
    // Invariant: sum of remaining weights equals sum of remaining bins.
    if(bins.size()==1){witness.emplace_back(bins[0],mask);return true;}
    int count=__builtin_popcountll(mask),need=0,selected=-1,best=1000;
    for(int i=0;i<(int)bins.size();++i){int b=mincount(bins[i],mask);need+=b;if(b<best){best=b;selected=i;}}
    if(need>count)return false;
    int target=bins[selected];vector<int> rest=bins;rest.erase(rest.begin()+selected);
    for(int k=best;k<=best+count-need;k+=2)if(choose(mask,0,k,target,mask,rest))return true;
    return false;
}
void visit(){
    ++total;Mask full=(Mask(1)<<m)-1;int need=0;for(int x:paths)need+=mincount(x,full);
    if(need>m){++impossible;return;}
    witness.clear();
    if(solve(full,paths)){Mask used=0;vector<int> sums;for(auto [x,b]:witness){int sum=0;for(int j=0;j<m;++j)if(b>>j&1)sum+=2*j+1;if((used&b)||sum!=x||!b||(b&~full))exit(3);used|=b;sums.push_back(sum);}sort(sums.begin(),sums.end());if(used!=full||sums!=paths)exit(3);++burnable;return;}
    cerr<<"COUNTEREXAMPLE m="<<m<<" need="<<need<<": ";for(int x:paths)cerr<<x<<' ';cerr<<'\n';exit(2);
}
void enumerate(int left,int sum,int lo){
    if(left==1){if(sum>=lo){paths.push_back(sum);visit();paths.pop_back();}return;}
    for(int x=lo;x<=sum/left;++x){paths.push_back(x);enumerate(left-1,sum-x,x);paths.pop_back();}
}
int main(int argc,char**argv){
    n=argc>1?stoi(argv[1]):9; lower=argc>2?stoi(argv[2]):78; int start=argc>3?stoi(argv[3]):27,end=argc>4?stoi(argv[4]):28;
    if(n<2 || n>20 || lower<1 || start<1 || end>40 || start>end){cerr<<"require 2 <= n <= 20, lower >= 1, 1 <= start <= end <= 40\n";return 1;}
    for(m=start;m<=end;++m){total=impossible=burnable=0;auto t=chrono::steady_clock::now();enumerate(n,m*m,lower);
        cout<<"n="<<n<<" lower="<<lower<<" m="<<m<<" total="<<total<<" impossible="<<impossible<<" burnable="<<burnable<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
}
