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
 int test=atoi(argv[1]);assert(test>=5&&test<=7);
 int m=(test==5?5:6),base=m+1;
 fp=fopen(argv[3],"wb");assert(fp);fprintf(fp,"p cnf %12d %12d\n",0,0);
 V all,oz;
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j)A[i][j]=fresh();
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
  int e=E[i][j]=E[j][i]=fresh(),x=A[i][j],y=A[j][i];
  clause({-x,-y});clause({-x,e});clause({-y,e});clause({x,y,-e});
  if(i==0)force(j<=3?x:j<=m?y:-e);
  all.push_back(e);if(i>=base)oz.push_back(e);
 }
 if(test==5){
  exact(all,57);
  auto t=countV(oz,35);force(t[32]);force(-t[34]);
  V p;for(int u=1;u<=3;u++)for(int v=base;v<N;v++)p.push_back(E[u][v]);
  auto h=countV(p,12);force(h[9]);force(-h[11]);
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
   auto v=countV(t,5);force(v[1]);force(-v[4]);if(m==6){force(v[2]);force(-v[3]);}
  }
  deg[i]=countV(r,9);force(deg[i][m-1]);force(-deg[i][8]);
  if(m==5)for(int j=5;j<8;j++)over.push_back(deg[i][j]);
  else force(-deg[i][6]);
 }
 if(m==5)exact(over,19);
 for(int i=0;i<N;i++){
  auto t=countV(tri[i],7);
  if(m==6){force(t[4]);force(-t[6]);if(test==7)force(t[5]);if(i==0&&test==6)force(-t[5]);}
  else{
   V many;
   for(int j=0;j<N;j++)if(i!=j)for(int a=5;a<8;a++)many.push_back(both(E[i][j],deg[j][a]));
   auto u=countV(many,7);
   // deg=5 implica sum(deg vecinos) <= 57 - 33 + t_i.
   for(int j=0;j<=6;j++){
    V l={deg[i][5],t[j]};
    if(j)l.push_back(-u[j-1]);clause(l);
   }
  }
  for(int j=i+1;j<N;j++){
   V co;
   for(int z=0;z<N;z++)if(z!=i&&z!=j)co.push_back(both(E[i][z],E[j][z]));
   auto v=countV(co,8);
   for(int a=m;a<=(m==5?8:6);a++)for(int b=m;b<=(m==5?8:6);b++)
    clause({E[i][j],deg[i][a],deg[j][b],-v[a+b-9]});
  }
 }
 for(int x=1;x<N;x++)for(int y=x+1;y<N;y++){
  if((x<=3)!=(y<=3)||(x<=m)!=(y<=m))continue;
  auto p=[&](int a){return a==x?y:a==y?x:a;};
  V u,v;
  for(int i=1;i<N;i++)for(int j=i+1;j<N;j++)if(i==x||j==x||i==y||j==y){
   int r=p(i),s=p(j);u.push_back(E[i][j]);v.push_back(E[r][s]);
   u.push_back(A[i][j]);v.push_back(A[r][s]);
  }
  lex(u,v);
 }
 if(test==7){
  V S={1,7,11},T={8,12,18};
  do{do{
   V w={0};w.insert(w.end(),S.begin(),S.end());w.insert(w.end(),T.begin(),T.end());
   vector<pair<V,int>> sig;
   for(int j=1;j<N;j++)if(!arc(j,0)&&!arc(0,j)){
    V b;
    for(int u:w){b.push_back(arc(u,j)||arc(j,u));b.push_back(arc(u,j));}
    sig.emplace_back(b,j);
   }
   sort(sig.begin(),sig.end());
   for(int i=0;i<12;i++){
    if(i)assert(sig[i].first!=sig[i-1].first);w.push_back(sig[i].second);
   }
   V t;
   for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j)t.push_back(arc(w[i],w[j])?-A[i][j]:A[i][j]);
   clause(t);
  }while(next_permutation(T.begin(),T.end()));
  }while(next_permutation(S.begin(),S.end()));
 }
 rewind(fp);fprintf(fp,"p cnf %12d %12d\n",n,nc);assert(!fclose(fp));
 printf("F5(19) e=57 tipo %d vars=%d clauses=%d\n",test,n,nc);
}
