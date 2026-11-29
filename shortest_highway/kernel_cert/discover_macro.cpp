// Untrusted proposal generator for canonical component keys and word records.
// The Lean forest checker independently covers the placement offsets of each
// proposed key and verifies both its return keys and its terminal reads.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace fs = std::filesystem;
using std::vector;
using Key = vector<int>;
using Word = __uint128_t;
constexpr int step = 512;
constexpr int bias = 256;
constexpr int originX = 0, originY = 0;
constexpr int dx[] = {0, 1, 0, -1}, dy[] = {1, 0, -1, 0};
struct KeyHash {
    size_t operator()(const Key& v) const {
        uint64_t h = 0xcbf29ce484222325ULL;
        for (auto x : v) h = (h ^ std::hash<int>{}(x)) * 0x100000001b3ULL;
        return h;
    }
};
struct ReadWord {
    Word bits;
    int length;
    bool operator==(const ReadWord& b) const {return length==b.length && bits==b.bits;}
};
struct WordHash {
    size_t operator()(ReadWord a) const {
        return a.length ^ uint64_t(a.bits) ^ (uint64_t(a.bits>>64)*1234567891011ULL);
    }
};
using Set = std::unordered_set<Key,KeyHash>;
struct Branch {int group, shift, first;};

class Discover {
    fs::path dir;
    int limit, level = 0;
    vector<Key> shapes;
    std::unordered_map<Key,int,KeyHash> ids;
    Set seen, outputs;
    std::unordered_set<ReadWord,WordHash> words;
    std::array<uint8_t,128*step> board{}, visited{}, time{};
    uint64_t ticks=0, nodes=0, terminals=0;

    static int cell(int x,int y) {
        if(x<0 || x>=128 || y< -255 || y>255)throw std::out_of_range("certifier grid");
        return x*step+y+bias;
    }
    static void toggle(Key& bitmap,int p) {
        auto it=std::find(bitmap.begin(),bitmap.end(),p);
        if(it==bitmap.end())bitmap.push_back(p);else bitmap.erase(it);
    }
    int shape(const Key& active) {
        if(active.empty())return -1;
        int minRow=bias;
        for(auto p:active)minRow=std::min(minRow,p%step-bias);
        int origin=minRow-(minRow&1);
        Key canonical;
        for(auto p:active)canonical.push_back(p-origin-bias);
        std::sort(canonical.begin(),canonical.end());
        auto it=ids.find(canonical);
        if(it!=ids.end())return it->second;
        int index=shapes.size();
        ids.emplace(canonical,index);
        shapes.push_back(std::move(canonical));
        return index;
    }
    void visit(const Key& groups,int available,const Key& active,int fromTime,int firstGroup) {
        ++nodes;
        int x=originX,y=originY,heading=1,t=0;
        Word word=0;
        Key footprint,trace;
        for(;t<104 && x>=0;++t){
            int p=cell(x,y);
            trace.push_back(p);
            if(!visited[p]){visited[p]=1;time[p]=t;footprint.push_back(p);}
            bool black=board[p];board[p]^=1;
            word|=Word(black)<<t;
            heading=(heading+(black?3:1))%4;
            x+=dx[heading];y+=dy[heading];
        }
        ticks+=t;
        if(x<0 && t<104 && level<limit){
            Key after=active;
            for(int p:footprint){
                auto it=std::find(after.begin(),after.end(),p);
                if(!board[p] && it!=after.end())after.erase(it);
                else if(board[p] && it==after.end())after.push_back(p);
            }
            int id=shape(after);
            Key output;
            if(id>=0)output.push_back(id);
            for(unsigned i=0;i<groups.size();i++)if((available>>i)&1)output.push_back(groups[i]);
            std::sort(output.begin(),output.end());
            if(!seen.count(output))outputs.insert(output);
        }
        if(x>=0 && t==104)++terminals;
        words.insert({word,t});
        for(auto p:trace)board[p]^=1;
        vector<Branch> branches;
        for(unsigned i=0;i<groups.size();i++){
            if(!(available>>i&1))continue;
            if(i && groups[i]==groups[i-1] && (available>>(i-1)&1))continue;
            const Key& source=shapes[groups[i]];
            vector<int> shifts;
            for(int p:footprint)for(int q:source){
                if(p/step!=q/step)continue;
                int shift=p%step-bias-q%step;
                if(!(shift&1) && std::find(shifts.begin(),shifts.end(),shift)==shifts.end())
                    shifts.push_back(shift);
            }
            for(int shift:shifts){
                int first=t;
                for(int q:source){
                    int p=cell(q/step,q%step+shift);
                    if(visited[p])first=std::min(first,int(time[p]));
                }
                if(first<fromTime || (first==fromTime && int(i)<firstGroup))continue;
                branches.push_back({int(i),shift,first});
            }
        }
        for(int p:footprint)visited[p]=0;
        for(auto [i,shift,first]:branches){
            Key attached, next=active;
            for(auto q:shapes[groups[i]]){
                int p=cell(q/step,q%step+shift);
                board[p]^=1;toggle(next,p);attached.push_back(p);
            }
            visit(groups,available^(1<<i),next,first,i+1);
            for(int p:attached)board[p]^=1;
        }
    }
public:
    Discover(fs::path dir,int limit):dir(dir),limit(limit) {}
    void run() {
        fs::create_directories(dir);
        Set current;current.insert(Key{});
        for(level=1;level<=limit;++level){
            std::ofstream keys(dir/("keys-"+std::to_string(level-1)+".tsv"));
            for(const auto& key:current){
                for(unsigned i=0;i<key.size();i++){if(i)keys<<' ';keys<<key[i];}
                keys<<'\n';
            }
            ticks=nodes=terminals=0;
            for(const auto& key:current)visit(key,(1<<key.size())-1,{},0,0);
            for(const auto& k:outputs)seen.insert(k);
            std::cout<<level<<" parents "<<current.size()<<" next "<<outputs.size()
                     <<" shapes "<<shapes.size()<<" nodes "<<nodes<<" ticks "<<ticks
                     <<" terminals "<<terminals<<" words "<<words.size()<<std::endl;
            current.swap(outputs);outputs.clear();
        }
        std::ofstream wordFile(dir/("words-"+std::to_string(limit)+".tsv"));
        for(auto w:words)wordFile<<std::dec<<w.length<<" "<<std::hex<<uint64_t(w.bits>>64)<<" "<<uint64_t(w.bits)<<"\n";
        std::ofstream tileFile(dir/("shapes-"+std::to_string(limit)+".tsv"));
        for(unsigned i=0;i<shapes.size();i++){
            tileFile<<i;
            for(auto q:shapes[i])tileFile<<" "<<q/step*256+q%step;
            tileFile<<'\n';
        }
    }
};
int main(int argc,char**argv){
    if(argc<2||argc>3){std::cerr<<"discover_macro DATA_DIRECTORY [LEVELS]\n";return 2;}
    int levels=argc>2?std::stoi(argv[2]):13;
    if(levels<1||levels>13)throw std::out_of_range("levels");
    Discover(argv[1],levels).run();
}
