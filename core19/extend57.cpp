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
int N;
bool arc(int i,int j){int x=(j-i+19)%19;return x==1||x==7||x==11;}
void no6(int s,int l,V& a){
 if(s==0){
  V t;for(int u:a)for(int v:a)if(u<v&&v>=19)t.push_back(E[u][v]);
  assert(!t.empty());clause(t);return;
 }
 for(int i=l;i<=N-s;i++){
  if(i<19 && a.size()>=4)continue;
  bool bad=false;
  if(i<19)for(int j:a)if(arc(i,j)||arc(j,i))bad=true;
  if(!bad){a.push_back(i);no6(s-1,i+1,a);a.pop_back();}
 }
}
int main(int argc,char**argv){
 assert(argc==4);
 N=19+atoi(argv[1]);assert(N>=24 && N<=29);
 fp=fopen(argv[3],"wb");assert(fp);fprintf(fp,"p cnf %12d %12d\n",0,0);
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j)A[i][j]=fresh();
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
  int e=E[i][j]=E[j][i]=fresh(),x=A[i][j],y=A[j][i];
  clause({-x,-y});clause({-x,e});clause({-y,e});clause({x,y,-e});
  if(j<19)force(arc(i,j)?x:arc(j,i)?y:-e);
  if(i>=19)force(i<24&&j>=24?-y:-e);
 }
 for(int i=0;i<N;i++){
  V p,q;
  for(int j=0;j<N;j++)if(i!=j){
   p.push_back(A[i][j]);q.push_back(A[j][i]);
   for(int k=j+1;k<N;k++)if(i!=k)clause({-A[i][j],-A[i][k],-E[j][k]});
  }
  force(-countV(p,6)[5-(i>=24)]);force(-countV(q,6)[5-(i>=19&&i<24)]);
 }
 V t;no6(6,0,t);
 V a[29];
 for(int i=19;i<N;i++){
  for(int j=0;j<19;j++){a[i].push_back(E[i][j]);a[i].push_back(A[i][j]);}
  if(i!=19&&i!=24)lex(a[i-1],a[i]);
 }
 for(int i=19;i<24;i++)for(int n:{1,7,11})for(int d=0;d<19;d++){
  V b;
  for(int j=0;j<19;j++){
   int u=(n*j+d)%19;
   b.push_back(E[i][u]);b.push_back(A[i][u]);
  }
  if(a[19]!=b)lex(a[19],b);
 }
 rewind(fp);fprintf(fp,"p cnf %12d %12d\n",n,nc);assert(!fclose(fp));
 printf("X19+%d variables=%d clauses=%d\n",N-19,n,nc);
}
