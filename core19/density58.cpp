#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <vector>
#include <algorithm>
using namespace std;
using V=vector<int>;
int A[30][30],E[30][30],n=0,nc=0;
FILE *fp;
int fresh(){return ++n;}
void clause(const V &v){
 for(int x:v){assert(x && abs(x)<=n);fprintf(fp,"%d ",x);}
 fputs("0\n",fp);nc++;
}
void force(int x){clause({x});}
int both(int x,int y){int h=fresh();clause({-h,x});clause({-h,y});clause({h,-x,-y});return h;}
V countV(const V& inp,int cap){
 int s=inp.size(); assert(s>0 && cap>0);if(s==1)return inp;
 V a=countV(V(inp.begin(),inp.begin()+s/2),cap),b=countV(V(inp.begin()+s/2,inp.end()),cap),c;
 for(int k=0;k<min(cap,s);k++)c.push_back(fresh());
 for(int i=0;i<=(int)a.size();i++)for(int j=0;j<=(int)b.size()&&i+j<=(int)c.size();j++){
  int k=i+j;
  if(k){V u={c[k-1]};if(i)u.push_back(-a[i-1]);if(j)u.push_back(-b[j-1]);clause(u);}
  if(k<(int)c.size()){V u={-c[k]};if(i<(int)a.size())u.push_back(a[i]);if(j<(int)b.size())u.push_back(b[j]);clause(u);}
 }
 return c;
}
void exact(const V& a,int k){auto t=countV(a,k+1);force(t[k-1]);force(-t[k]);}
void lex(const V& a,const V& b){
 int prev=0;
 for(int i=0;i<(int)a.size();i++){
  int x=a[i],y=b[i];V u={-x,y};if(prev)u.push_back(-prev);clause(u);
  if(i+1==(int)a.size())break;
  int p=fresh();V f={x,y,p},t={-x,-y,p};if(prev){f.push_back(-prev);t.push_back(-prev);}clause(f);clause(t);
  prev=p;
 }
}
#include <string>
#include <array>
constexpr int N=19;
bool arc(int i,int j){int x=(j-i+19)%19;return x==1||x==7||x==11;}
int main(int argc,char**argv){
 assert(argc==4);

 int val=atoi(argv[1]);int e0=val/100, tag=val%100;
 int m=tag/10,o=tag%10,base=m+1,mind=min(m,6),maxd=m==7?7:8;
 assert(58<=e0 && e0<=61 && m>=4 && m<=8 && o<=4 && o>=m-o);
 fp=fopen(argv[3],"wb");assert(fp);fprintf(fp,"p cnf %12d %12d\n",0,0);
 V all,oz;
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j)A[i][j]=fresh();
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
  int e=E[i][j]=E[j][i]=fresh(),x=A[i][j],y=A[j][i];
  clause({-x,-y});clause({-x,e});clause({-y,e});clause({x,y,-e});
  if(i==0)force(j<=o?x:j<=m?y:-e);
  all.push_back(e);if(i>=base)oz.push_back(e);
 }

 if(m==4||m==5)exact(all,e0);
 if(m==4)exact(oz,42);
 if(m==5||m==4){
  for(int x=base;x<N;x++){
   V p,q;
   for(int y=base;y<N;y++)if(y!=x){p.push_back(A[x][y]);q.push_back(A[y][x]);}
   auto o=countV(p,4),i=countV(q,4);
   force(-o[3]);force(-i[3]);
   if(m==4){force(o[2]);force(i[2]);}
   for(int k=1;k<=3;k++)clause({i[k-1],o[3-k]});
  }
 }
 if(mind==6){
  if(e0==58&&m==8)for(int j=1;j<N;j++){V p;for(int z=0;z<N;z++)if(z!=j)p.push_back(E[j][z]);exact(p,6);}
 }

 if(m==5){
  auto t=countV(oz,40);force(t[32]);force(-t[39]);
  if(o==3){
   V p;for(int u=1;u<=3;u++)for(int v=base;v<N;v++)p.push_back(E[u][v]);
   auto h=countV(p,17);force(h[9]);force(-h[e0-46]);force(-t[e0-23]);
  }
 }
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)for(int d=c+1;d<N;d++)for(int e=d+1;e<N;e++)
  clause({E[a][b],E[a][c],E[a][d],E[a][e],E[b][c],E[b][d],E[b][e],E[c][d],E[c][e],E[d][e]});
 V deg[N],tri[N],over;
 for(int i=0;i<N;i++){
  V p,q,r;
  for(int j=0;j<N;j++)if(i!=j){
   p.push_back(A[i][j]);q.push_back(A[j][i]);r.push_back(E[i][j]);
   for(int k=j+1;k<N;k++)if(i!=k){
    clause({-A[i][j],-A[i][k],-E[j][k]});
    if(i<j){
     int h=both(E[i][j],both(E[i][k],E[j][k]));
     for(int z:{i,j,k})tri[z].push_back(h);
    }
   }
  }
  for(auto &t:{p,q}){

   auto v=countV(t,5);force(-v[4]);if(mind==6|| (mind==5&&e0<=59))force(v[1]);
  }
  deg[i]=countV(r,9);force(deg[i][mind-1]);force(-deg[i][maxd]);
  for(int j=mind;j<maxd;j++)over.push_back(deg[i][j]);
 }
 exact(over,2*e0-N*mind);
 for(int i=0;i<N;i++){
  V d;
  for(int j=0;j<N;j++)if(i!=j)for(int a=mind;a<maxd;a++)d.push_back(both(E[i][j],deg[j][a]));
  auto h=countV(d,20),t=countV(tri[i],17);
  for(int k=mind;k<=6;k++){
   int c=k==4?42:k==5?33:26;
   for(int a=0;a<=16;a++){
    // t>= k*mind + extra + c - e0
    int f=e0+a+1-k*mind-c;
    if(f>int(h.size()))continue;
    V g={deg[i][k],t[a]};
    if(k>mind)g.push_back(-deg[i][k-1]);
    if(f>0)g.push_back(-h[f-1]);
    clause(g);
   }
  }
  for(int dir:{0,1}){

   V gain,side;
   for(int j=0;j<N;j++)if(i!=j){
    int u=dir?A[j][i]:A[i][j];side.push_back(u);
    for(int k=mind;k<maxd;k++)gain.push_back(both(u,deg[j][k]));
   }
   auto v=countV(side,4);auto w=countV(gain,20);
   for(int k=mind;k<=maxd;k++)for(int b=2;b<=4;b++){
    int need=b==2?10-k:b==3?15-k:28-2*k;
    for(int a=0;a<=16;a++){
     int r=a+need-b*(mind-1);if(r<=0)continue;
     V g={-v[b-1],deg[i][k]};
     if(k>mind)g.push_back(-deg[i][k-1]);
     if(b<4)g.push_back(v[b]);if(a>0)g.push_back(-t[a-1]);
     if(r<=int(w.size()))g.push_back(w[r-1]);clause(g);
    }
   }
  }
  for(int j=i+1;j<N;j++){
   V co;
   for(int z=0;z<N;z++)if(z!=i&&z!=j)co.push_back(both(E[i][z],E[j][z]));
   auto v=countV(co,8);
   for(int a=mind;a<=maxd;a++)for(int b=mind;b<=maxd;b++){
    V s={E[i][j],deg[i][a],deg[j][b]};if(a+b>=9)s.push_back(-v[a+b-9]);clause(s);
   }
  }
 }
 for(int x=1;x<N;x++)for(int y=x+1;y<N;y++){
  if((x<=o)!=(y<=o)||(x<=m)!=(y<=m))continue;
  auto p=[&](int a){return a==x?y:a==y?x:a;};
  V u,v;
  for(int i=1;i<N;i++)for(int j=i+1;j<N;j++)if(i==x||j==x||i==y||j==y){
   int r=p(i),s=p(j);u.push_back(E[i][j]);v.push_back(E[r][s]);
   u.push_back(A[i][j]);v.push_back(A[r][s]);
  }
  lex(u,v);
 }

 assert(val==5842||val==5853||val==5884||val==5874);
 const char* bs[]={
"111100000000000000000001100000000001000010000000001010000010100010000000000011001000000000100000000000110000100000010000000010100000000100000100000010000011000000000000001000100001000100001000001000000000000110010000001000100010000000001010000000000100001100000000000001000000010000110000010000000100000100010000000000101000000000000001000011",
"111100000000000000000001100000000001000010000000001010000010100010000000000011001000000000100000000000110000100000010000000100100000000100000010000010000100001000000000001010100000000100000101000000000000000010010001001000011000000000001010000000000001001100000000000100000000100000101000010000000001000100010000000000110000000000000100000011",
"111100000000000000000000100000000011000001100000100000000010100010000000000011001000000000100000000100000001100000010001000000100000000000001100000010000010000010000000001000100001000100000000110000000000000110001000001000000010000010000000000001100100010001000000100000010100001000000000011000000100000000000000100000001100000010000000001010",
"111100000000000000000000100000000011000001100000100000000010100010000000000011001000000000100000010100000000100000000001000001100000000000001100000010000000100010000000001010000001000100000001000010000000000010101000001000000001010000000000000100100100010000100010000000010100000100000000011000001000000000000001000000001010000010000000001100"};
 if(val==5874) for(const char*s:bs){V u;for(int x=1;x<=342;x++)u.push_back(s[x-1]==49?-x:x);clause(u);}

 rewind(fp);fprintf(fp,"p cnf %12d %12d\n",n,nc);assert(!fclose(fp));
 printf("F5(19) e=%d tipo %d vars=%d clauses=%d\n",e0,tag,n,nc);
}
