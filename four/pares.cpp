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
const int M[4][5]={{3,7,13,25,30},{3,13,14,21,27},{3,13,21,25,30},{3,13,21,27,28}};
int main(int argc,char**argv){
 assert(argc==4);int id=atoi(argv[1])-1;assert(id>=0&&id<4);
 fp=fopen(argv[3],"wb");assert(fp);fprintf(fp,"p cnf %12d %12d\n",0,0);
 for(int x=0;x<30;x++)for(int y=0;y<30;y++)if(x!=y)A[x][y]=fresh();
 for(int x=0;x<30;x++)for(int y=x+1;y<30;y++){
  int e=E[x][y]=E[y][x]=fresh(),a=A[x][y],b=A[y][x];
  clause({-a,-b});clause({-a,e});clause({-b,e});clause({a,b,-e});
 }
 for(int j=1;j<30;j++)force(j<=5?A[0][j]:j<=10?A[j][0]:-E[0][j]);
 for(int x=1;x<=10;x++)for(int y=x+1;y<=10;y++){
  if(x<=5&&y>=6&&(M[id][x-1]>>(y-6)&1))force(A[x][y]);
  else {force(-E[x][y]);}
 }
 for(int x=0;x<30;x++){
  V out,in;
  for(int y=0;y<30;y++)if(y!=x){out.push_back(A[x][y]);in.push_back(A[y][x]);}
  exact(out,5);exact(in,5);
 }
 for(int x=0;x<30;x++)for(int y=0;y<30;y++)if(y!=x&&E[x][y])
 for(int z=y+1;z<30;z++)if(z!=x&&E[x][z]&&E[y][z])clause({-A[x][y],-A[x][z],-E[y][z]});
 V prev;
 for(int y=11;y<30;y++){
  
  V cur;
  for(int x=1;x<=5;x++)cur.push_back(A[y][x]);
  for(int x=6;x<=10;x++)cur.push_back(A[x][y]);
  for(int x=1;x<=5;x++)cur.push_back(A[x][y]);
  for(int x=6;x<=10;x++)cur.push_back(A[y][x]);
  if(!prev.empty())lex(prev,cur);
  prev=cur;
 }


 for(int x=0;x<30;x++)for(int y=x+1;y<30;y++){
  V a[4];
  for(int z=0;z<30;z++)if(z!=x&&z!=y){
   a[0].push_back(both(A[x][z],A[y][z]));
   a[1].push_back(both(A[z][x],A[z][y]));
   a[2].push_back(both(A[x][z],A[z][y]));
   a[3].push_back(both(A[y][z],A[z][x]));
  }
  for(int i=0;i<4;i++)a[i]=countV(a[i],3);
  V u;
  for(int i=0;i<3;i++)for(int k=0;k<3;k++)for(int l=0;l<3;l++){
   if(i==0?(k<1||l<1):(i==1?(k>1||l>1):(k!=0||l!=0)))continue;
   int p=fresh();u.push_back(p);int b[4]={i,i,k,l};
   for(int j=0;j<4;j++){
    if(b[j])clause({-p,a[j][b[j]-1]});
    clause({-p,-a[j][b[j]]});
   }
  }
  assert(u.size()==9);u.push_back(E[x][y]);clause(u);
 }
 rewind(fp);fprintf(fp,"p cnf %12d %12d\n",n,nc);assert(!fclose(fp));
 printf("igualdad %d vars=%d clauses=%d\n",id+1,n,nc);
}
