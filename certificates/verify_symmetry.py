"""No numerical libraries, no optimizer: verify the symmetric quadratic bound."""
import json,sys
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
a=json.load(open(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('symmetry.json')))
T=F(a['target']); D=a['den_in']; Q=a['den_dual']
assert D>0 and Q>0
assert T>1 and ((54*T*T-35)/13)**2<13
def cm(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def sc(x,a):return x[0]*a,x[1]*a
def phase(s,k):
 assert s in (-1,1) and -D<=k<=D
 return F(s*(D*D-k*k),D*D+k*k),F(2*s*k*D,D*D+k*k)
V=[];U=[]
for (t,u,s),co in a['vertices']:
 t,u=F(t),F(u)
 assert s in (-1,1) and F(1,7)<=t<=1 and 0<=u<=1
 E=(s*(1-u*u)/(1+u*u),2*u/(1+u*u))
 R=[F(1),t,t*t,E[0]*(1-t*t),0,0,0,-E[1]*(1-t*t)]
 val=F(0)
 for k,b in co:
  assert b>=0;val+=F(b,Q)
  w,z,o=phase(*k[:2]),phase(*k[2:4]),phase(*k[4:])
  x=cm(z,((2+w[0])/3,w[1]/3))
  y=cm(z,(w[0]-1,w[1]))
  C=[o,cm(o,x),cm(o,cm(x,x)),sc(cm(o,cm(y,y)),F(2,9))]
  vec=[v[0] for v in C]+[-v[1] for v in C]
  for i,x in enumerate(vec):R[i]-=F(b,Q)*x
 val+=sum(abs(x)*(F(5,4) if i in (3,7) else 1)for i,x in enumerate(R))
 U.append(val);V.append((t,u,s))
boxes={-1:[],1:[]}
best=F(0)
for i,j,k,l in a['boxes']:
 (t0,u0,s),(t0a,u1,sa),(t1,u0a,sb),(t1a,u1a,sc)=[V[m] for m in (i,j,k,l)]
 assert t0==t0a and t1==t1a and u0==u0a and u1==u1a and s==sa==sb==sc and t0<t1 and u0<u1
 cap=max(U[m] for m in (i,j,k,l))+F(9,16)*(t1-t0)**2+F(5,8)*(u1-u0)**2
 best=max(best,cap)
 assert cap<T
 boxes[s].append((t0,t1,u0,u1))
for axis,B in boxes.items():
 ts=sorted({x for z in B for x in z[:2]})
 assert ts[0]==F(1,7) and ts[-1]==1
 for l,h in zip(ts,ts[1:]):
  v=F(0)
  for a,b in sorted((x,y)for t,u,x,y in B if t<=l and u>=h):
   assert a==v
   v=b
  assert v==1
print('Valid rational cover:',len(V),'vertices,',sum(map(len,boxes.values())),'boxes. Largest certified upper:',float(best))
