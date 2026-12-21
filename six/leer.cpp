// Lector de las instancias DIMACS r1..r6 de orden 30. No genera ni resuelve SAT.
// C++17. Las comprobaciones no dependen de assert ni de opciones del compilador.
#include <algorithm>
#include <array>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using List=vector<int>;
using Perfil=array<int,4>;
using Matriz=array<int,5>;
constexpr Matriz matrices[6]={{3,7,25,28,30},{3,7,27,28,28},{3,13,21,26,30},
                             {3,13,22,27,28},{7,7,25,26,28},{7,11,21,26,28}};
size_t lineno=1;
string section;
void ok(bool cond, const char* text) {
  if(!cond) throw runtime_error(text);
}
int arc(int i,int j) {
  ok(i!=j && 0<=i && i<30 && 0<=j && j<30, "extremos inválidos");
  return i*29+j+int(j<i);
}
int edge(int i,int j) {
  if (i>j) swap(i,j);
  ok(i>=0 && j<30 && i<j,"pareja inválida");
  return 871+i*(59-i)/2+(j-i-1);
}
int bits(int m) {return __builtin_popcount(m);}
int sq(int x) {return x*x;}
bool member(const List& xs,int x) {return find(xs.begin(),xs.end(),x)!=xs.end();}

struct Reader {
  istream& in;
  int vars,lines,seen=1305,root;
  long long counters=0,unions=0,witnesses=0,orient=0,tt=0,triples=0,commons=0,lex=0;
  string line;
  List buff;
  bool ready=false;
  int target=0;
  array<pair<int,int>,1306> endpoints{};
  explicit Reader(istream& input,int id):in(input),root(id) {
    section="cabecera";
    string p,c,s;
    ok(bool(getline(in,line)),"falta cabecera");
    istringstream h(line);
    ok(bool(h>>p>>c>>vars>>lines) && !(h>>s) && p=="p" && c=="cnf" &&
       vars>=1305 && vars<1000000 && lines>0, "cabecera DIMACS");
    for(int i=0;i<30;i++) for(int j=0;j<30;j++) if(i!=j) {
      endpoints[arc(i,j)]={i,j};
      if(i<j)endpoints[edge(i,j)]={i,j};
    }
  }
  const List& peek() {
    if(ready) return buff;
    ++lineno;
    ok(bool(getline(in,line)),"fin prematuro de DIMACS");
    const char* p=line.data(); const char* end=p+line.size();
    buff.clear();
    for(;;) {
      int v=0;
      auto r=from_chars(p,end,v);
      ok(r.ec==errc{} && v>=-vars && v<=vars,"literal DIMACS");
      p=r.ptr;
      if(!v){ok(p==end && !buff.empty(),"fin o cláusula vacía");break;}
      buff.push_back(v);
      ok(p<end && *p==' ', "separador de literal");++p;
    }
    ready=true;return buff;
  }
  const List& take() {peek();ready=false;return buff;}
  void unit(int x) {const auto& c=take();ok(c.size()==1 && c.front()==x,"unidad de umbral");}
  int fresh() {ok(seen<vars, "auxiliar fuera de rango");return ++seen;}
  // Lee un bloque pequeño y calcula por evaluación su relación completa.
  template<class Predicate> void relation(List inputs,int n,Predicate expected) {
    const int limit=1<<inputs.size();
    int possible=(1<<limit)-1;
    while(n--) {
      const auto& c=take();
      int mask=0;
      for(int literal:c) {
        auto it=find(inputs.begin(),inputs.end(),abs(literal));
        ok(it!=inputs.end(),"variable ajena a la tabla de verdad");
        int idx=int(it-inputs.begin());
        for(int p=0;p<limit;p++) if(((p>>idx)&1)==(literal>0))mask|=1<<p;
      }
      possible &= mask;
    }
    for(int p=0;p<limit;p++)ok(((possible>>p)&1)==expected(p),"tabla de verdad incorrecta");
  }
  int gate(int a,int b) {
    int z=fresh();
    relation({a,b,z},3,[](int p){return bool(p&4)==((p&3)==3);});
    return z;
  }
  void axes() {
    section="grafo orientado";
    for(int e=871;e<=1305;e++) {
      auto [i,j]=endpoints[e];
      relation({arc(i,j),arc(j,i),e},4,[](int p){return p==0||p==5||p==6;});
      ++orient;
    }
    section="raíz y enlace";
    set<int> units;
    for(int n=0;n<74;n++) {
      const auto& c=take();ok(c.size()==1 && units.insert(c.front()).second,"unidad repetida o ausente");
    }
    Matriz a=matrices[root-1];
    array<int,11> degrees{};
    for(int i=1;i<30;i++) {
      int x=i<=5 ? arc(0,i) : (i<=10 ? arc(i,0) : -edge(0,i));
      ok(units.erase(x)==1,"vecindario de la raíz");
    }
    for(int e=871;e<=1305;e++) {
      auto [i,j]=endpoints[e];if(i<1 || j>10) continue;
      bool yes=i<=5 && j>=6 && (a[i-1] & (1<<(j-6)));
      if(yes){degrees[i]++;degrees[j]++;}
      ok(units.erase(yes?arc(i,j):-e)==1,"el enlace no coincide con el representante");
    }
    ok(units.empty(),"unidad sin interpretar");
    int total=0,squares=0,dispersion=0;
    for(int j=1;j<=10;j++){
      total+=degrees[j];squares+=sq(degrees[j]);dispersion+=sq(degrees[j]-3);
    }
    ok(total==30 && (dispersion==0 || dispersion==2),"pesos de la matriz");
    target=19*10+squares-50;
    cout<<"r"<<root<<" M=";
    for(int v:a) cout<<v<<" ";
    cout<<"V="<<dispersion<<" umbral="<<target<<"\n";
  }
  // En cada nodo reconstruimos los dos conjuntos de fronteras de umbral.
  // Los bits de cada hijo son por inducción el termómetro de su cardinal.
  List tree(const List& ids,int lo,int hi,int cap) {
    const int width=min(cap,hi-lo);
    if(hi-lo==1)return {ids[lo]};
    int mid=(lo+hi)/2;
    List a=tree(ids,lo,mid,cap);
    List b=tree(ids,mid,hi,cap);
    const int na=int(a.size()),nb=int(b.size()),start=seen+1;
    List result;
    for(int k=0;k<width;k++)result.push_back(fresh());
    List low((na+1)*(nb+1)),high(low.size());
    auto pos=[&](int i,int j){return (nb+1)*i+j;};
    while(true) {
      const auto& cl=peek();
      int v=abs(cl.front());
      if(v<start || v>seen || cl.size()<2)break;
      ok(cl.size()<=3,"más de dos hijos en una cláusula de suma");
      const bool lower=cl.front()>0;
      int ix=-1,jx=-1;
      for(size_t p=1;p<cl.size();p++) {
        int lit=cl[p];ok((lit<0)==lower,"signo de hijo en suma");
        auto x=find(a.begin(),a.end(),abs(lit));
        if(x!=a.end()){ok(ix==-1,"hijo izquierdo repetido");ix=int(x-a.begin())+int(lower);continue;}
        auto y=find(b.begin(),b.end(),abs(lit));
        ok(y!=b.end() && jx==-1,"hijo derecho inválido");jx=int(y-b.begin())+int(lower);
      }
      if(ix<0)ix=lower?0:na;
      if(jx<0)jx=lower?0:nb;
      int& mark=(lower?low:high)[pos(ix,jx)];
      ok(!mark,"frontera repetida");mark=v-start+1;
      take();
    }
    // En un vértice (i,j) la frontera inferior fija el bit i+j.
    // La superior niega el bit i+j+1. Se comprueba cada vértice del rectángulo.
    for(int i=0;i<=na;i++)for(int j=0;j<=nb;j++){
      int s=i+j,at=pos(i,j);
      ok(low[at]==(s<=width?s:0),"frontera inferior del totalizador");
      ok(high[at]==(s<width?s+1:0),"frontera superior del totalizador");
      ++witnesses;
    }
    ++unions;return result;
  }
  List count(const List& ids,int cap) {
    ++counters;
    set<int> keys(ids.begin(),ids.end());
    ok(!ids.empty() && keys.size()==ids.size() && *keys.begin()>=1 && *keys.rbegin()<=seen,
       "entradas repetidas o inválidas en una suma");
    return tree(ids,0,int(ids.size()),cap);
  }
  void local() {
    for(int i=0;i<30;i++) {
      section="TT";
      set<int> touched;
      for(int n=0;n<406;n++) {
        const auto& c=take();
        ok(c.size()==3 && c[0]<0 && c[0]>=-870 && c[1]<0 && c[1]>=-870, "literales TT");
        auto [x,y]=endpoints[-c[0]];auto [u,z]=endpoints[-c[1]];
        ok(x==i && u==i && y!=z && c[2]==-edge(y,z) && touched.insert(-c[2]).second,"cobertura TT");
        ++tt;
      }
      section="semigrados";
      List outgoing,incoming;
      for(int j=0;j<30;j++) if(i!=j){outgoing.push_back(arc(i,j));incoming.push_back(arc(j,i));}
      for(const List* l:{&outgoing,&incoming}){auto d=count(*l,6);unit(d[4]);unit(-d[5]);}
    }
    section="independientes";
    vector<unsigned> masks;
    array<int,1306> last{};
    for(int line=1;line<=593775;line++) {
      const auto& c=take();ok(c.size()==15,"tamaño de cláusula I6");
      unsigned mask=0;
      for(int var:c){
        ok(871<=var && var<=1305 && last[var]!=line,"adyacencia inválida o repetida en I6");
        last[var]=line;
        auto [a,b]=endpoints[var];mask|=(1u<<a)|(1u<<b);
      }
      ok(bits(mask)==6,"I6 no consta de seis vértices");masks.push_back(mask);
    }
    sort(masks.begin(),masks.end());
    ok(adjacent_find(masks.begin(),masks.end())==masks.end(),"sextetas duplicadas");
  }
  void global() {
    section="vecinos comunes y triángulos";
    array<List,30> tri;
    set<unsigned> triangle_masks;
    for(int e=871;e<=1305;e++) {
      auto [i,j]=endpoints[e];
      List common;
      for(int k=0;k<30;k++) if(i!=k && j!=k) {
        int z=gate(edge(i,k),edge(j,k));common.push_back(z);++commons;
        if(j<k) {
          int t=gate(e,z);
          ok(triangle_masks.insert((1u<<i)|(1u<<j)|(1u<<k)).second,"terna duplicada");
          tri[i].push_back(t);tri[j].push_back(t);tri[k].push_back(t);++triples;
        }
      }
      int fifth=count(common,5).at(4);
      const auto& c=take();
      ok(c.size()==2 && member(c,e) && member(c,-fifth),"tope de cuatro no adyacentes");
    }
    ok(triples==4060 && commons==435*28,"cobertura de ternas");
    section="triángulos por vértice";
    List extra;
    for(auto& row:tri) {
      ok(row.size()==406,"incidencias de triángulos");
      auto t=count(row,18);
      unit(t[14]); unit(-t[17]);extra.push_back(t[15]);extra.push_back(t[16]);
    }
    unit(-count(extra,10).at(9));
  }
  void sorted_prefixes(const List& left,const List& right) {
    section="orden lexicográfico";
    ok(left.size()==20 && right.size()==20,"ancho de firma");
    int prev=0;
    for(int l=0;l<20;l++){
      List inputs{left[l],right[l]};
      bool begin=l==0,end=l==19;
      if(!begin)inputs.push_back(prev);
      if(!end){prev=fresh();inputs.push_back(prev);}
      relation(inputs,end?1:3,[=](int p){
        bool active=begin || bool(p&4),x=bool(p&1),y=bool(p&2);
        if(!active)return true;
        if(x!=y)return !x;
        return end || bool(p&(begin?4:8));
      });
    }
    ++lex;
  }
  void profiles() {
    List last,all_marks,score;
    // Se generan perfiles por el número total de contactos, sin leer encode.cpp.
    set<Perfil> feasible;
    for(int total=0;total<=4;total++)for(int u=0;u<=total;u++)
      for(int i=0;i<=u;i++)for(int k=0;k<=total-u;k++){
        int j=u-i,l=total-u-k;
        if(min(i,j)+min(k,l)>0)feasible.insert({i,j,k,l});
      }
    for(int v=11;v<30;v++) {
      section="firmas";
      List data;
      array<List,4> sides;
      for(int a=1;a<=5;a++) {
        sides[0].push_back(arc(v,a));sides[1].push_back(arc(a+5,v));
        sides[2].push_back(arc(a,v));sides[3].push_back(arc(v,a+5));
      }
      for(auto& part:sides){data.insert(data.end(),part.begin(),part.end());part=count(part,5);}
      if(v>11)sorted_prefixes(last,data);
      last=data;
      section="selectores de perfiles";
      set<Perfil> remaining=feasible;
      List selectors,weights;
      for(size_t idx=0;idx<feasible.size();idx++){
        int p=fresh();selectors.push_back(p);
        Perfil lo{0,0,0,0},hi{5,5,5,5};
        while(peek().front()==-p){
          const auto& c=take();ok(c.size()==2,"longitud del selector");
          int k=c[1],hits=0;
          for(int d=0;d<4;d++){
            const List& axis=sides[d];
            auto it=find(axis.begin(),axis.end(),abs(k));
            if(it==axis.end())continue;
            hits++;int b=int(it-axis.begin());
            if(k>0)lo[d]=max(lo[d],b+1);
            else hi[d]=min(hi[d],b);
          }
          ok(hits==1,"selector ajeno a la firma");
        }
        ok(lo==hi && remaining.erase(lo)==1,"perfil no único o no admisible");
        auto [i,j,k,l]=lo;
        if(i==2 && j==2)all_marks.push_back(p);
        weights.push_back(10+2*i*j-sq(k)-sq(l));
      }
      ok(remaining.empty() && take()==selectors,"disyunción de perfiles");
      section="pesos de traza";
      List measured(selectors.size(),0);
      for(int n=0;n<18;n++){
        int h=fresh();score.push_back(h);
        for(size_t j=0;j<selectors.size();j++){
          const auto& c=take();
          ok(c.size()==2 && c[0]==-selectors[j] && abs(c[1])==h,"peso no definido");
          if(c[1]>0)measured[j]++;
        }
      }
      ok(measured==weights, "peso distinto de la contribución a la traza desplazada");
    }
    section="umbral de marcas y de traza";
    ok(all_marks.size()==19 && score.size()==342,"cobertura de marcas o de pesos");
    unit(count(all_marks,4).at(3));unit(count(score,target).at(target-1));
    cout<<"  perfiles="<<feasible.size()<<" x 19; comparadores="<<lex<<"\n";
  }
  void verify() {
    axes();local();global();profiles();section="fin de archivo";
    ok(!ready && !getline(in,line) && in.eof() && !in.bad(),"cláusula extra o error de lectura");
    ok(lineno==size_t(lines+1) && seen==vars,"dimensiones reales y cabecera");
    cout<<"  orientaciones="<<orient<<" TT="<<tt<<" I6=593775 ternas="<<triples
        <<" contactos="<<commons<<"\n";
    cout<<"  totalizadores="<<counters<<" nodos="<<unions<<" puntos="<<witnesses<<"\n";
    cout<<"  variables="<<seen<<" clausulas="<<lines<<" sin sobrantes; OK\n";
  }
};
int main(int argc,char**argv){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  try{
    ok(argc==3,"uso: leer ID_ARCHIVO  RUTA_CNF (o - para entrada estándar)");
    string id=argv[1];ok(id.size()==1 && id[0]>='1' && id[0]<='6',"identificador 1..6");
    ifstream f;
    if(string(argv[2])!="-"){f.open(argv[2]);ok(f.is_open(),"no se pudo abrir la CNF");}
    istream& in=f.is_open()?static_cast<istream&>(f):cin;
    Reader r(in,id[0]-'0');r.verify();
  }catch(const exception& e) {
    cerr<<"FALLO línea "<<lineno<<" bloque "<<section<<" ("<<e.what()<<")\n";
    return 1;
  }
}
