// Convert untrusted group/word catalogs into whole-excursion certificate hints.
// Inputs and outputs use the data directory supplied on the command line.
#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace fs = std::filesystem;
using std::vector;
using Word = __uint128_t;
using Key = vector<int>;
constexpr uint32_t none = UINT32_MAX;
constexpr int column = 256;
constexpr int boardSize = column * 64;
struct Hash {
    size_t operator()(const Key& v) const {
        uint64_t h = 0xcbf29ce484222325ULL;
        for (int x : v) h = (h ^ uint32_t(x)) * 0x100000001b3ULL;
        return h;
    }
};
struct Probe {
    int time;
    int slot;
    int dy;
    bool operator<(const Probe& p) const {
        if (time != p.time) return time < p.time;
        if (slot != p.slot) return slot < p.slot;
        return dy < p.dy;
    }
};
using Placement = std::pair<int,int>;
void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}
int address(int x,int y) {
    require(0<=x && x<64 && -128<=y && y<128, "position outside packed board");
    return x*column+y+128;
}
std::ifstream input(const fs::path& p) {
    std::ifstream in(p);
    if (!in) throw std::runtime_error("could not open "+p.string());
    return in;
}
Key parse(const std::string& line) {
    std::istringstream s(line);
    Key out;
    for (int n; s>>n;) out.push_back(n);
    return out;
}
void put(std::ostream& out,uint64_t n,unsigned bytes) {
    for(unsigned i=0;i<bytes;i++) out.put(char(n>>(8*i)));
}
struct Catalog {
    vector<Key> tiles;
    std::unordered_map<Key,int,Hash> tileID, keyID;
    std::map<std::pair<int,Word>,int> words;
    vector<Key> roots;
    explicit Catalog(const fs::path& dir,int rank) {
        std::string line;
        auto file = input(dir/"shapes-13.tsv");
        while (std::getline(file,line)) {
            auto row = parse(line);
            require(!row.empty() && row[0]==int(tiles.size()),"shape order");
            row.erase(row.begin());
            tileID.emplace(row,int(tiles.size()));
            tiles.push_back(std::move(row));
        }
        int index=0;
        for(int k=0;k<=12;k++){
            auto keys=input(dir/("keys-"+std::to_string(k)+".tsv"));
            while(std::getline(keys,line)){
                auto row=parse(line);
                keyID.emplace(row,index++);
                if(k==rank) roots.push_back(std::move(row));
            }
        }
        auto wordsFile=input(dir/"words-13.tsv");
        int t; uint64_t hi,lo;
        while(wordsFile>>std::dec>>t>>std::hex>>hi>>lo)
            words.emplace(std::make_pair(t,(Word(hi)<<64)|lo),0);
        index=0;
        for(auto& entry:words)entry.second=index++;
    }
};
struct Exporter {
    Catalog& cat;
    std::ostream& out;
    bool keep;
    std::array<uint8_t,boardSize> board{};
    std::array<int16_t,boardSize> firstVisit;
    uint64_t nodes=0;
    Exporter(Catalog& c,std::ostream& o,bool keep):cat(c),out(o),keep(keep) {
        firstVisit.fill(-1);
    }
    void visit(const Key& left,const Key& active,const vector<Placement>& excluded){
        ++nodes;
        int x=0,y=0,dir=1,t=0;
        Word w=0;
        Key visited,trace;
        static constexpr int dx[]={0,1,0,-1}, dy[]={1,0,-1,0};
        for(;t<104 && x>=0;++t){
            int p=address(x,y);
            int b=board[p]; w|=Word(b)<<t;
            if(firstVisit[p]<0){firstVisit[p]=t;visited.push_back(p);}
            trace.push_back(p);board[p]^=1;
            dir=(dir+(b?3:1))%4;
            x+=dx[dir];y+=dy[dir];
        }
        int shift=0,added=255;
        uint32_t next=none;
        if(keep && t<104){
            Key combined=active;
            for(int p:visited){
                auto it=std::find(combined.begin(),combined.end(),p);
                if(board[p] && it==combined.end())combined.push_back(p);
                else if(!board[p] && it!=combined.end())combined.erase(it);
            }
            Key target=left;
            if(!combined.empty()){
                int lowest=128;
                for(int p:combined)lowest=std::min(lowest,(p%column)-128);
                shift=lowest-(lowest&1);
                for(int& p:combined)p-=128+shift;
                std::sort(combined.begin(),combined.end());
                int shape=cat.tileID.at(combined);
                auto where=std::lower_bound(target.begin(),target.end(),shape);
                added=int(where-target.begin()); target.insert(where,shape);
            }
            next=cat.keyID.at(target);
        }
        for(int p:trace)board[p]^=1;
        vector<Probe> probes;
        for(unsigned i=0;i<left.size();++i){
            if(i && left[i]==left[i-1])continue;
            const auto& shape=cat.tiles[left[i]];
            std::array<int16_t,511> earliest;earliest.fill(105);
            vector<int> offsets;
            for(int q:visited)for(int p:shape){
                if(q/column!=p/column)continue;
                int off=(q%column)-128-(p%column);
                if(off&1)continue;
                int j=off+255;
                require(j>=0 && j<511,"offset outside finite domain");
                if(earliest[j]==105)offsets.push_back(off);
                earliest[j]=std::min(earliest[j],firstVisit[q]);
            }
            for(int off:offsets){
                if(std::find(excluded.begin(),excluded.end(),Placement(left[i],off))!=excluded.end())continue;
                probes.push_back({earliest[off+255],int(i),off});
            }
        }
        for(int q:visited)firstVisit[q]=-1;
        std::sort(probes.begin(),probes.end());
        put(out,cat.words.at({t,w}),4);
        put(out,next,4);put(out,uint16_t(shift),2);put(out,added,1);
        require(probes.size()<=65535,"too many probes");
        put(out,probes.size(),2);
        vector<Placement> denied=excluded;
        for(auto p:probes){
            int shape=left[p.slot];
            put(out,p.slot,1);put(out,uint16_t(p.dy),2);
            Key rem=left;rem.erase(rem.begin()+p.slot);
            Key act=active;
            for(int pos:cat.tiles[shape]){
                int at=address(pos/column,pos%column+p.dy);
                board[at]^=1;
                auto it=std::find(act.begin(),act.end(),at);
                if(it==act.end())act.push_back(at);else act.erase(it);
            }
            visit(rem,act,denied);
            for(int pos:cat.tiles[shape])board[address(pos/column,pos%column+p.dy)]^=1;
            denied.emplace_back(shape,p.dy);
        }
    }
};
int main(int argc,char** argv) {
    if(argc!=3){std::cerr<<"export_macro DATA_DIRECTORY RANK\n";return 2;}
    fs::path dir=argv[1];int rank=std::stoi(argv[2]);
    require(0<=rank && rank<=12,"rank out of bounds");
    Catalog cat(dir,rank);
    auto name=dir/("cert-"+std::to_string(rank)+".bin");
    auto temp=name;temp+=".tmp";
    std::ofstream os(temp,std::ios::binary);
    os.write("KMC1",4);
    Exporter ex(cat,os,rank<12);
    for(const auto& g:cat.roots)ex.visit(g,{},{});
    os.close();require(bool(os),"certificate write failed");fs::rename(temp,name);
    std::cout<<"rank "<<rank<<", "<<cat.roots.size()<<" keys, "<<ex.nodes<<" macro nodes\n";
}
