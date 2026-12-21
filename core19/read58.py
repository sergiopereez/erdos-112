"""Read every clause, validate the relabellings and compare the Lean input."""
import ast
import itertools as it
import re
from pathlib import Path
assert __debug__
home=Path(__file__).resolve().parent
C=range(19)
def pairs(s):return it.combinations(s,2)
def strings(s):return re.findall('"([01]{342})"',(home/s).read_text())
def bit(s,x,y):return int(s[18*x+y-(x<y)]) if x!=y else 0
def masks(s):return [sum(bit(s,i,j)<<j for j in C)for i in C]
blocked=(home/'bloqueos.txt').read_text().splitlines()
reps=(home/'reps.txt').read_text().splitlines()
assert reps==strings('extend58.cpp')and len(reps)==1
assert blocked==strings('density58.cpp')and len(blocked)==4
lean=(home/'lean/Blocks58.lean').read_text()
matrix=ast.literal_eval(lean.split('def rows58 : List (List Nat) := ')[1].split('def toBlock')[0])
assert matrix==[masks(w) for w in reps+blocked]
for s in reps+blocked:
 assert s.count('1')==58
 a=[[bit(s,i,j) for j in C] for i in C]
 assert not any(a[i][j]*a[j][i] for i,j in pairs(C))
 assert not any(a[i][j]*a[i][k]*a[j][k]for i,j,k in it.permutations(C,3))
 assert all(any(a[i][j]+a[j][i]for i,j in pairs(t))for t in it.combinations(C,5))
for v,w in zip(blocked,(home/'testigos.txt').read_text().splitlines(),strict=True):
 k,r,*perm=map(int,w.split())
 assert sorted(perm)==list(C)and r==k==0
 assert all(bit(v,perm[i],perm[j])==bit(reps[k],i,j)for i,j in it.permutations(C,2))
print('Checked all four blocks, the extension representative and the five Lean row tables')

def read(path):
 f=path.open('rb')
 a,b,nc,mc=f.readline().split();assert (a,b)==(b'p',b'cnf')
 n=m=0
 def fresh():
  nonlocal n
  n+=1;return n
 def check(*xs):
  nonlocal m
  m+=1; assert xs and all(0<abs(x)<=n for x in xs)
  t=tuple(map(int,f.readline().split()))
  assert t==xs+(0,),(path,m,t[:10],xs[:10])
 def conj(x,y):
  z=fresh();check(-z,x);check(-z,y);check(z,-x,-y);return z
 def cnt(k,s):
  if len(s)==1:return s
  mid=len(s)//2
  left=cnt(k,s[:mid]);right=cnt(k,s[mid:])
  out=[fresh()for _ in range(min(k,len(s)))]
  for i,j in it.product(range(len(left)+1),range(len(right)+1)):
   t=i+j
   if t>len(out):continue
   if t:check(out[t-1],*([-left[i-1]]if i else []),*([-right[j-1]]if j else []))
   if t<len(out):check(-out[t],*left[i:i+1],*right[j:j+1])
  return out
 def exact(k,s):
  w=cnt(k+1,s);check(w[k-1]);check(-w[k])
 def lex(s,t):
  h=[]
  for j,(x,y)in enumerate(zip(s,t,strict=True)):
   check(-x,y,*h)
   if j+1<len(s):
    v=fresh();check(x,y,v,*h);check(-x,-y,v,*h);h=[-v]
 ext=path.stem.startswith('E')
 k0,out=map(int,path.stem[-2:]);lo=min(k0,6);hi=7 if k0==7 else 8
 N=range(29 if ext else 19)
 Y=range(1+k0,19)
 a={(i,j):fresh()for i,j in it.permutations(N,2)};e={}
 for i,j in pairs(N):
  x,y=a[i,j],a[j,i]
  z=e[i,j]=e[j,i]=fresh()
  check(-x,-y);check(-x,z);check(-y,z);check(x,y,-z)
  if ext:
   if i>=19:check(-y if i<24<=j else -z)
  elif i==0:check(x if j<=out else y if j<=k0 else -z)
 if not ext:
  yg=[e[p]for p in pairs(Y)]
  if k0 in (4,5):
   exact(58,[e[p]for p in pairs(N)])
   if k0==4:exact(42,yg)
   for i in Y:
    u=cnt(4,[a[i,j]for j in Y if i!=j])
    v=cnt(4,[a[j,i]for j in Y if i!=j])
    check(-u[3]);check(-v[3])
    if k0==4:check(u[2]);check(v[2])
    for h in range(3):check(v[h],u[2-h])
  if k0==8:
   for i in range(1,19):exact(6,[e[i,j]for j in N if j!=i])
  if k0==5:
   t=cnt(40,yg);check(t[32]);check(-t[39])
   v=cnt(17,[e[x,y]for x in (1,2,3)for y in Y])
   check(v[9]);check(-v[12]);check(-t[35])
  for S in it.combinations(N,5):check(*(e[p]for p in pairs(S)))
 tri=[[]for _ in N];deg=[];extra=[]
 for i in N:
  U=[j for j in N if i!=j]
  for j,k in pairs(U):
   check(-a[i,j],-a[i,k],-e[j,k])
   if not ext and i<j:
    b=conj(e[i,j],conj(e[i,k],e[j,k]))
    for z in (i,j,k):tri[z].append(b)
  for s in (0,1):
   t=cnt(6 if ext else 5,[a[j,i]if s else a[i,j]for j in U])
   if ext:check(-t[5-int(19<=i<24 if s else i>=24)])
   else:
    check(-t[4])
    if lo>4:check(t[1])
  if not ext:
   d=cnt(9,[e[i,j]for j in U]);deg.append(d)
   check(d[lo-1]);check(-d[hi]);extra.extend(d[lo:hi])
 if ext:
  for s in it.combinations(N,6):
   if s[4]>=19:check(*(e[p]for p in pairs(s)))
  def key(i):return [z for j in C for z in(e[i,j],a[i,j])]
  for i in (19,24):
   for j in range(i,i+4):lex(key(j),key(j+1))
  v=fresh()
  for p in it.permutations(C,2):check(-v,a[p] if bit(reps[0],*p)else -a[p])
  check(v)
 else:
  exact(116-19*lo,extra)
  for i in N:
   U=[j for j in N if j!=i]
   h=cnt(20,[conj(e[i,j],t)for j in U for t in deg[j][lo:hi]])
   t=cnt(17,tri[i])
   def guard(k):return [-deg[i][k-1]]if k>lo else []
   for k in range(lo,7):
    for l in range(17):
     need=59+l-k*lo-{4:42,5:33,6:26}[k]
     if need<=len(h):check(deg[i][k],t[l],*guard(k),*([-h[need-1]]if need>0 else []))
   for s in (0,1):
    side=[a[j,i]if s else a[i,j]for j in U]
    w=[conj(x,r)for j,x in zip(U,side)for r in deg[j][lo:hi]]
    v=cnt(4,side);g=cnt(20,w)
    for k in range(lo,hi+1):
     for b in (2,3,4):
      hits={2:10-k,3:15-k,4:28-2*k}[b]
      for l in range(17):
       need=l+hits-b*(lo-1)
       if need<=0:continue
       check(-v[b-1],deg[i][k],*guard(k),*v[b:b+1],*([-t[l-1]]if l else []),*g[need-1:need])
   for j in range(i+1,19):
    v=cnt(8,[conj(e[i,z],e[j,z])for z in U if z!=j])
    for r,s in it.product(range(lo,hi+1),repeat=2):
     check(e[i,j],deg[i][r],deg[j][s],*([-v[r+s-9]]if r+s>=9 else []))
  W=range(1,19)
  for x,y in pairs(W):
   if x<=out<y or x<=k0<y:continue
   def p(i):return y if x==i else x if y==i else i
   t=[(i,j)for i,j in pairs(W)if x in (i,j)or y in (i,j)]
   def key(L):return [z for i,j in L for z in(e[i,j],a[i,j])]
   lex(key(t),key([(p(i),p(j))for i,j in t]))
  if k0==7:
   for s in blocked:check(*[-r if bit(s,*p)else r for p,r in a.items()])
 assert not f.read().strip()and (n,m)==(int(nc),int(mc))
 print(path,n,m,'OK',flush=True)
 f.close()
for name in ['P5842','P5853','P5884','P5874','E5874']:read(Path(name+'.cnf'))
