"""Relee DIMACS y cada testigo de bloqueo sin utilizar el generador."""
from itertools import combinations as choose, permutations
from collections import Counter
import json,sys,hashlib
from pathlib import Path
assert __debug__
def verify(idx,H):
 m=30
 name='D'+str(idx); V=range(m)
 f=open(name+'.cnf','rb')
 p,c,nvars,ncs=f.readline().split()
 assert p==b'p' and c==b'cnf'
 refs=[]
 def new():
  refs.append(None)
  return len(refs)
 cnt=0
 def check(*xs):
  nonlocal cnt
  cnt+=1
  assert tuple(map(int,f.readline().split()))==(*xs,0),cnt
 arc={(i,j):new() for i in V for j in V if i!=j}
 edges={}
 for i,j in choose(V,2):
  h=edges[i,j]=edges[j,i]=new()
  a,b=arc[i,j],arc[j,i]
  check(-a,-b);check(-a,h);check(-b,h);check(a,b,-h)
 def total(t,k):
  if len(t)==1:return t
  a=total(t[:len(t)//2],k);b=total(t[len(t)//2:],k)
  k=min(k,len(t));r=[new() for _ in range(k)]
  for i in range(len(a)+1):
   for j in range(len(b)+1):
    if 0<i+j<=k:check(r[i+j-1],*([-a[i-1]] if i else []),*([-b[j-1]] if j else []))
    if i+j<k:check(-r[i+j],*a[i:i+1],*b[j:j+1])
  return r
 def prod(x,y):
  z=new();check(-z,x);check(-z,y);check(z,-x,-y)
  return z
 A=arc;E=edges;L=range(1,6);R=range(6,11)
 for x in V[1:]:check(A[0,x] if x in L else A[x,0] if x in R else -E[0,x])
 for x,y in choose(range(1,11),2):check(A[x,y] if x in L and y in R and H[x-1]>>(y-6)&1 else -E[x,y])
 for x in V:
  for t in [[A[x,y] for y in V if y!=x],[A[y,x] for y in V if y!=x]]:
   r=total(t,6);check(r[4]);check(-r[5])
 for x in V:
  for y,z in choose([v for v in V if v!=x],2):check(-A[x,y],-A[x,z],-E[y,z])
 last=None
 for v in range(11,30):
  col=[A[v,a] for a in L]+[A[b,v] for b in R]+[A[a,v] for a in L]+[A[v,b] for b in R]
  if last is not None:
   prev=[]
   for j,(x,y) in enumerate(zip(last,col)):
    check(-x,y,*prev)
    if j<19:
     h=new();check(x,y,h,*prev);check(-x,-y,h,*prev)
     prev=[-h]
  last=col
 for x,y in choose(V,2):
  vals=[]
  for z in V:
   if z!=x and z!=y:vals.append([prod(A[x,z],A[y,z]),prod(A[z,x],A[z,y]),prod(A[x,z],A[z,y]),prod(A[y,z],A[z,x])])
  r=[total(b,3) for b in zip(*vals)]
  options=[]
  for prof in T:
   h=new();options.append(h)
   for col,i in zip(r,prof):
    if i>0:check(-h,col[i-1])
    check(-h,-col[i])
  check(*options,E[x,y])
 assert f.read()==b'' and (len(refs),cnt)==(int(nvars),int(ncs))
 print('D%d OK'%idx,H,len(refs),cnt,flush=True)
M=[[3,7,13,25,30],[3,13,14,21,27],[3,13,21,25,30],[3,13,21,27,28]]
T=[(0,0,k,l) for k in (1,2) for l in (1,2)]+[(1,1,k,l) for k in (0,1) for l in (0,1)]+[(2,2,0,0)]
for idx,H in enumerate(M,1):verify(idx,H)
