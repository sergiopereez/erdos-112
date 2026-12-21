"""Relee toda la fórmula, incluidas las cláusulas de exclusión. Python 3."""
import itertools as it
from pathlib import Path
assert __debug__
def arc(i,j):return int((j-i)%19 in (1,7,11))
def adj(i,j):return arc(i,j)+arc(j,i)
def unordered(l):return it.combinations(l,2)
w=range(19)
assert sum(arc(i,j) for i in w for j in w)==57
assert all(adj(i,j)<=1 and (i!=j or not adj(i,j))for i in w for j in w)
assert not any(arc(i,j)*arc(i,k)*arc(j,k) for i,j,k in it.permutations(w,3))
assert all(any(adj(i,j) for i,j in unordered(t)) for t in it.combinations(w,5))
assert all(arc(i,j)==arc((n*i+d)%19,(n*j+d)%19) for i in w for j in w for d in w for n in (1,7,11))
print('Z19 OK 57 arcos, 5814 ternas ordenadas, 11628 subconjuntos, 57 automorfismos comprobados')
def run(f):
 h=open(f,'rb');head=h.readline().split();nv,nc=map(int,head[2:])
 n=c=0
 def fresh():
  nonlocal n
  n+=1;return n
 def check(*a):
  nonlocal c
  c+=1
  assert tuple(map(int,h.readline().split()))==(*a,0),c
 def both(a,b):
  t=fresh();check(-t,a);check(-t,b);check(t,-a,-b);return t
 def cnt(k,V):
  l=len(V)
  if l==1:return V
  U=cnt(k,V[:l//2]);W=cnt(k,V[l//2:])
  R=[fresh() for _ in range(min(l,k))]
  for a in range(len(U)+1):
   for b in range(min(len(R)-a,len(W))+1):
    if a+b:check(R[a+b-1],*([-U[a-1]] if a else []),*([-W[b-1]] if b else []))
    if a+b<len(R):check(-R[a+b],*U[a:a+1],*W[b:b+1])
  return R
 def exact(k,V):
  a=cnt(k+1,V);check(a[k-1]);check(-a[k])
 def lex(U,W):
  prev=[]
  for j,(a,b) in enumerate(zip(U,W,strict=True)):
   check(-a,b,*prev)
   if j+1<len(U):
    z=fresh();check(a,b,z,*prev);check(-a,-b,z,*prev);prev=[-z]
 p=f.stem[0];tag=int(f.stem[1:])
 N=19 if p=='P' else 19+tag
 m=5 if tag==5 else 6
 V=range(N);A={(i,j):fresh() for i in V for j in V if i!=j};E={}
 for i,j in unordered(V):
  t=E[i,j]=E[j,i]=fresh();x,y=A[i,j],A[j,i]
  check(-x,-y);check(-x,t);check(-y,t);check(x,y,-t)
  if p=='P':
   if not i:check(x if j<=3 else y if j<=m else -t)
  elif j<19:check(x if arc(i,j) else y if arc(j,i) else -t)
  elif i>=19:check(-y if i<24<=j else -t)
 if p=='P':
  if m==5:
   exact(57,[E[k] for k in unordered(V)])
   a=cnt(35,[E[k] for k in unordered(range(6,N))]);check(a[32]);check(-a[34])
   a=cnt(12,[E[u,v] for u in range(1,4) for v in range(6,N)]);check(a[9]);check(-a[11])
  for t in it.combinations(V,5):check(*(E[k] for k in unordered(t)))
 deg=[];over=[];tri=[[] for i in V]
 for i in V:
  w=[j for j in V if i!=j]
  for j,k in unordered(w):
   check(-A[i,j],-A[i,k],-E[j,k])
   if p=='P' and i<j:
    b=both(E[i,j],both(E[i,k],E[j,k]))
    for z in [i,j,k]:tri[z].append(b)
  for s in (0,1):
   a=cnt(5 if p=='P' else 6,[A[j,i] if s else A[i,j] for j in w])
   if p=='P':
    check(a[1]);check(-a[4])
    if m==6:check(a[2]);check(-a[3])
   else:check(-a[5-int(19<=i<24 if s else i>=24)])
  if p=='P':
   d=cnt(9,[E[i,j] for j in w]);deg.append(d);check(d[m-1]);check(-d[8])
   if m==5:over+=d[5:8]
   else:check(-d[6])
 if p=='E':
  for t in it.combinations(V,6):
   if any(j<19 and adj(i,j) for i,j in unordered(t)):continue
   check(*(E[i,j] for i,j in unordered(t) if j>=19))
  def row(i,b=1,d=0):return [z for j in range(19) for z in (E[i,(b*j+d)%19],A[i,(b*j+d)%19])]
  for i in range(19,N):
   if i not in (19,24):lex(row(i-1),row(i))
  for i,b,d in it.product(range(19,24),(1,7,11),range(19)):
   if (i,b,d)!=(19,1,0):lex(row(19),row(i,b,d))
 else:
  if m==5:exact(19,over)
  for i in V:
   t=cnt(7,tri[i])
   if m==6:
    check(t[4]);check(-t[6])
    if tag==7 or not i:check(t[5] if tag==7 else -t[5])
   else:
    a=cnt(7,[both(E[i,j],x) for j in V if i!=j for x in deg[j][5:8]])
    for r in range(7):check(deg[i][5],t[r],*([-a[r-1]] if r else []))
   for j in range(i+1,N):
    a=cnt(8,[both(E[i,z],E[j,z]) for z in V if z!=i and z!=j])
    for u,v in it.product(range(m,9 if m==5 else 7),repeat=2):check(E[i,j],deg[i][u],deg[j][v],-a[u+v-9])
  for block in (range(1,4),range(4,m+1),range(m+1,N)):
   for x,y in unordered(block):
    r=list(V);r[x],r[y]=y,x
    def bits(r):return [t for i,j in unordered(range(1,N)) if x in (i,j) or y in (i,j) for t in (E[r[i],r[j]],A[r[i],r[j]])]
    lex(bits(V),bits(r))
  if tag==7:
   for s in it.permutations([1,7,11]):
    for t in it.permutations([8,12,18]):
     order=[0,*s,*t]
     def key(j):return [(adj(i,j),arc(i,j)) for i in order]
     order+=sorted(set(V)-set(order),key=key)
     check(*((-x if arc(order[i],order[j]) else x) for (i,j),x in A.items()))
 assert c==nc and n==nv and not h.read().strip()
 print(f,n,c,'OK')
for f in sorted(Path('.').glob('*.cnf')):run(f)
