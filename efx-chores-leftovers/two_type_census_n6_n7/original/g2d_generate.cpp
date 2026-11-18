// Finite selector master: pick the first uncovered (composition, ratio).
// A returned labelled assignment removes every covered ratio of that composition.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Counts = std::array<int,4>; // neither, A only, B only, both cheap
using Ratio = std::pair<int,int>;
struct GroupSearch {
    int n, first;
    Counts counts;
    std::vector<int> types;
    std::vector<Ratio> ratios;
    unsigned full;
    explicit GroupSearch(int agents, int group, Counts mult, std::vector<Ratio> grid)
        : n(agents), first(group), counts(mult), ratios(std::move(grid)) {
        for (int t=0;t<4;++t) types.insert(types.end(), counts[t], t);
        full=(1U<<ratios.size())-1;
    }
    int cost(int group,int t,Ratio r) const {
        return (t&(1<<group)) ? r.second : r.first;
    }
    unsigned coverage(const std::string& owners) const {
        if (owners.size()!=types.size()) throw std::runtime_error("wrong allocation length");
        std::array<Counts,9> held{};
        for (size_t k=0;k<types.size();++k) {
            int a=owners[k]-'0';
            if (a<0 || a>=n) throw std::runtime_error("bad owner");
            ++held[a][types[k]];
        }
        unsigned mask=0;
        for (size_t ix=0;ix<ratios.size();++ix) {
            Ratio r=ratios[ix];
            bool ok=true;
            for (int group=0;group<2 && ok;++group) {
                int min_total=1000000, max_trimmed=0;
                for (int a=0;a<n;++a) {
                    int total=0, least=r.first;
                    for (int t=0;t<4;++t) if (held[a][t]) {
                        int weight=cost(group,t,r);
                        total+=weight*held[a][t]; least=std::min(least,weight);
                    }
                    min_total=std::min(min_total,total);
                    if ((a<first)==(group==0)) max_trimmed=std::max(max_trimmed,total-least);
                }
                ok=max_trimmed<=min_total;
            }
            if (ok) mask|=1U<<ix;
        }
        return mask;
    }
    // Within each identical-agent group, assign the costliest chore to a
    // least-loaded bundle; resolve ties using cost from the other group's view.
    std::string pack(Counts a_share, Ratio r, int tie) const {
        std::vector<Counts> held(n);
        for (int g=0;g<2;++g) {
            int begin=g?first:0,end=g?n:first;
            std::array<int,4> order{0,1,2,3};
            std::sort(order.begin(),order.end(),[&](int t,int u){
                if (cost(g,t,r)!=cost(g,u,r)) return cost(g,t,r)>cost(g,u,r);
                return tie&1 ? t<u : t>u;
            });
            std::vector<int> load(n),other(n);
            for (int t:order) {
                int num=g?counts[t]-a_share[t]:a_share[t];
                for (int k=0;k<num;++k) {
                    int pick=begin;
                    for (int j=begin+1;j<end;++j) {
                        if (load[j]<load[pick] || (load[j]==load[pick] &&
                            (tie&2 ? other[j]>other[pick] : other[j]<other[pick]))) pick=j;
                    }
                    ++held[pick][t];
                    load[pick]+=cost(g,t,r);
                    other[pick]+=cost(1-g,t,r);
                }
            }
        }
        // Canonical labels among identical agents, then among identical chores.
        std::sort(held.begin(),held.begin()+first);
        std::sort(held.begin()+first,held.end());
        std::string owners;
        for (int t=0;t<4;++t)
            for (int j=0;j<n;++j) owners.append(held[j][t],char('0'+j));
        return owners;
    }
    std::string find(unsigned missing,int pivot) const {
        Ratio r=ratios[pivot];
        std::vector<Counts> splits;
        for (int a=0;a<=counts[0];++a)
            for (int b=0;b<=counts[1];++b)
                for (int c=0;c<=counts[2];++c)
                    for (int d=0;d<=counts[3];++d) splits.push_back({a,b,c,d});
        // Try own-cheap placements first, favoring balanced per-agent burden.
        auto score=[&](const Counts& x) {
            int total_a=0,total_b=0;
            for(int t=0;t<4;++t) {
                total_a+=x[t]*cost(0,t,r);
                total_b+=(counts[t]-x[t])*cost(1,t,r);
            }
            return std::abs((n-first)*total_a-first*total_b)+
                (counts[1]-x[1]+x[2])*(r.first-r.second);
        };
        std::stable_sort(splits.begin(),splits.end(),[&](const Counts& a,const Counts& b){
            return score(a)<score(b);
        });
        std::string best;
        int best_count=0;
        for(const auto& x:splits) {
            for(int tie=0;tie<4;++tie) {
                std::string owners=pack(x,r,tie);
                unsigned covered=coverage(owners)&missing;
                if (!(covered&(1U<<pivot))) continue;
                int nc=__builtin_popcount(covered);
                if (nc>best_count) {best=owners;best_count=nc;}
                if (covered==missing) return best;
            }
            if (best_count) return best;
        }
        return {};
    }
};
int main(int argc,char** argv) {
    if (argc<6) return 2;
    const int n=std::stoi(argv[1]), first=std::stoi(argv[2]), m=std::stoi(argv[3]);
    std::string pool=argv[4], pending=argv[5];
    if(n<2||n>9||first<1||first>n/2||m<1) return 2;
    std::vector<Ratio> grid;
    for(int j=6;j<argc;++j){
        std::string arg=argv[j];size_t sep=arg.find('/');
        if(sep==std::string::npos) return 2;
        grid.emplace_back(std::stoi(arg.substr(0,sep)),std::stoi(arg.substr(sep+1)));
    }
    if(grid.empty()||grid.size()>30) return 2;
    std::map<Counts,std::vector<std::string>> old;
    { std::ifstream in(pool); Counts k; std::string labels;
      while(in>>k[0]>>k[1]>>k[2]>>k[3]>>labels) old[k].push_back(labels);
      if(in.bad()) throw std::runtime_error("pool error"); }
    std::ofstream out(pool,std::ios::app), open(pending);
    if(!out||!open) throw std::runtime_error("cannot open work files");
    int missing=0,added=0,profiles=0;
    for(int a=0;a<=m;++a) for(int b=0;b<=m-a;++b) for(int c=0;c<=m-a-b;++c){
        Counts k{a,b,c,m-a-b-c};
        GroupSearch search(n,first,k,grid);
        unsigned remaining=search.full;
        ++profiles;
        for(const auto& w:old[k]) remaining&=~search.coverage(w);
        while(remaining) {
            int ix=__builtin_ctz(remaining);
            auto w=search.find(remaining,ix);
            if(w.empty()){
                open<<a<<" "<<b<<" "<<c<<" "<<k[3]<<" "<<ix<<"\n";open.flush();
                remaining&=~(1U<<ix);++missing; continue;
            }
            out<<a<<" "<<b<<" "<<c<<" "<<k[3]<<" "<<w<<"\n";out.flush();
            if (!out) throw std::runtime_error("pool write failed");
            remaining&=~search.coverage(w);++added;
        }
    }
    std::cout<<"profiles "<<profiles<<" new_witnesses "<<added<<" pending "<<missing<<"\n";
}
