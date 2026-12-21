#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <vector>
#include <algorithm>
using namespace std;
using V=vector<int>;
constexpr int M[6][5]={{3,7,25,28,30},{3,7,27,28,28},{3,13,21,26,30},{3,13,22,27,28},{7,7,25,26,28},{7,11,21,26,28}};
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
void noI6(int l,V& s){
 if(s.size()==6){V u;for(int a:s)for(int b:s)if(a<b)u.push_back(E[a][b]);clause(u);return;}
 for(int x=l;x<=30-(6-(int)s.size());x++){s.push_back(x);noI6(x+1,s);s.pop_back();}
}
void lex(const V& a,const V& b){
 int prev=0;
 for(int i=0;i<(int)a.size();i++){
  int x=a[i],y=b[i];V u={-x,y};if(prev)u.push_back(-prev);clause(u);
  if(i+1==(int)a.size())break;
  int p=fresh();V f={x,y,p},t={-x,-y,p};if(prev){f.push_back(-prev);t.push_back(-prev);}clause(f);clause(t);
  prev=p;
 }
}
int main(int argc,char**argv){
 assert(argc==3);int id=atoi(argv[1])-1;assert(id>=0&&id<6);
 fp=fopen(argv[2],"wb");assert(fp);fprintf(fp,"p cnf %12d %12d\n",0,0);
 for(int i=0;i<30;i++)for(int j=0;j<30;j++)if(i!=j)A[i][j]=fresh();
 for(int i=0;i<30;i++)for(int j=i+1;j<30;j++){
  int e=E[i][j]=E[j][i]=fresh(),x=A[i][j],y=A[j][i];
  clause({-x,-y});clause({-x,e});clause({-y,e});clause({x,y,-e});
 }
 for(int j=1;j<30;j++)force(j<=5?A[0][j]:j<=10?A[j][0]:-E[0][j]);
 int var=0,ones=0;
 for(int i=0;i<5;i++){
  int r=0,c=0;
  for(int j=0;j<5;j++){
   bool v=(M[id][i]>>j)&1;force(v?A[1+i][6+j]:-E[1+i][6+j]);
   r+=v;c+=(M[id][j]>>i)&1;
   if(i<j){force(-E[1+i][1+j]);force(-E[6+i][6+j]);}
  }
  var+=(r-3)*(r-3)+(c-3)*(c-3);ones+=r;
 }
 assert(ones==15&&(var==0||var==2));
 for(int i=0;i<30;i++){
  V out,in;
  for(int j=0;j<30;j++)if(j!=i){
   out.push_back(A[i][j]);in.push_back(A[j][i]);
   for(int k=j+1;k<30;k++)if(k!=i)clause({-A[i][j],-A[i][k],-E[j][k]});
  }
  exact(out,5);exact(in,5);
 }
 V s;noI6(0,s);
 V tris[30],extra;
 for(int i=0;i<30;i++)for(int j=i+1;j<30;j++){
  V q;
  for(int k=0;k<30;k++)if(k!=i&&k!=j){
   int h=both(E[i][k],E[j][k]);q.push_back(h);
   if(k>j){int t=both(E[i][j],h);for(int x:{i,j,k})tris[x].push_back(t);}
  }
  clause({E[i][j],-countV(q,5)[4]});
 }
 for(int i=0;i<30;i++){
  assert(tris[i].size()==406);
  V t=countV(tris[i],18);force(t[14]);force(-t[17]);
  extra.push_back(t[15]);extra.push_back(t[16]);
 }
 force(-countV(extra,10)[9]);
 V marks,score,prev;
 for(int y=11;y<30;y++){
  V bits,t[4];
  for(int a=1;a<=5;a++){
   int b=a+5;
   t[0].push_back(A[y][a]);t[1].push_back(A[b][y]);t[2].push_back(A[a][y]);t[3].push_back(A[y][b]);
  }
  for(auto& d:t){bits.insert(bits.end(),d.begin(),d.end());d=countV(d,5);}
  if(!prev.empty())lex(prev,bits);
  prev=bits;
  V choose,weights;
  for(int i=0;i<=4;i++)for(int j=0;j<=4;j++)for(int k=0;k<=4;k++)for(int l=0;l<=4;l++){
   if(i+j+k+l>4||min({i+k,i+l,j+k,j+l})<1)continue;
   int p=fresh();choose.push_back(p);
   int br[]={i,j,k,l};
   for(int d=0;d<4;d++){
    int u=br[d];if(u)clause({-p,t[d][u-1]});clause({-p,-t[d][u]});
   }
   if(i==2&&j==2)marks.push_back(p);
   int weight=10+2*i*j-k*k-l*l;assert(weight>=0&&weight<=18);
   weights.push_back(weight);
  }
  clause(choose);
  for(int u=1;u<=18;u++){
   int h=fresh();score.push_back(h);
   for(int j=0;j<(int)choose.size();j++)clause({-choose[j],weights[j]>=u?h:-h});
  }
 }
 assert(marks.size()==19);force(countV(marks,4)[3]);
 int threshold=230+var;force(countV(score,threshold)[threshold-1]);
 rewind(fp);fprintf(fp,"p cnf %12d %12d\n",n,nc);assert(!fclose(fp));
 printf("instance %d V=%d vars=%d clauses=%d\n",id+1,var,n,nc);
}
