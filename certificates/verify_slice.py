"""Deterministic rational cover for the global slice bound. NumPy only for integer arrays."""
from fractions import Fraction as F
from math import isqrt
from bisect import bisect_left
from functools import lru_cache
import numpy as np,sys
SCALE=10**8
def sd(x):
    assert x>=0
    return isqrt(x.numerator*SCALE*SCALE//x.denominator)
def su(x):
    z=sd(x)
    return F(z+(F(z*z,SCALE*SCALE)<x),SCALE)
def ie(E,a):return 2*a+E
def integrand_upper(U,D):
    x,y=su(8*U),su(8*D)
    if x+y==0:return F(0)
    return (14*x**4+43*x**3*y+62*x*x*y*y+43*x*y**3+14*y**4)/(14*(x+y)**3)-2*U
@lru_cache(None)
def tangent(n):
    return tuple(((1-t*t)/(1+t*t),2*t/(1+t*t)) for t in (F(i,n) for i in range(n+1)))
@lru_cache(None)
def indices(k):
    ix=np.arange(k,dtype=np.int64)
    return ix[:,None,None]<=ix[None,:,None],ix[None,:,None]<=ix[None,None,:]
def hex_upper(low,high,e,n):
    if e==0:return su(8*high)-2*low
    A,B=su(8*high),su(8*e)
    c=2*low/A
    pp=tangent(n)
    verts=[]
    for (p,q),(r,s) in zip(pp,pp[1:]):
        det=p*s-q*r
        x=(s-q)/det-c
        if x<0:break
        y=(p-r)/det
        verts.append((x,y))
    verts.append((F(0),min((1-p*c)/q for p,q in pp if q>0)))
    coords=[(int(x*A*SCALE),int(y*B*SCALE)) for x,y in verts]
    coords=[(x,-y) for x,y in reversed(coords)]+coords
    k=len(coords)
    dm=np.zeros((k,k),dtype=np.int64);dp=dm.copy()
    def ceil(z):
        r=isqrt(z)
        return r+(r*r<z)+3
    for i,(x,y) in enumerate(coords):
        for j in range(i,k):
            u,v=coords[j]
            dm[i,j]=dm[j,i]=ceil((x-u)**2+(y-v)**2)
            dp[i,j]=dp[j,i]=ceil((x+u)**2+(y+v)**2)
    mask1,mask2=indices(k)
    vals=dm[:,:,None]+dm[None,:,:]+dp[:,None,:]
    return F(int(vals[mask1&mask2].max()),2*SCALE)

# In a feasible cell beta <= (max f-g)/(1-s^2), only s in [.35,.65].
hs=[F(i,200) for i in range(10,91)]
W=10**8
def fl(x): return (x.numerator*W)//x.denominator
def ce(x): return -fl(-x)
ss=[]
for i in range(7000,13000,2):
    l,r=F(i,20000),F(i+2,20000)
    t=max(l,min(F(1,2),r))
    K=[]
    for h in hs:
        v=h*h/(1-h*h)
        z=F(sd(1+v*(1-r*r)),SCALE)
        K.append((fl((1+l)*2*h/(1+h*r)),ce((1+r)*v/(1+z))))
    ss.append((ce(t*(1-t)),K,1/(1-r*r)))
K=np.asarray([k for p,k,w in ss],dtype=np.int64)
PROD=np.asarray([p for p,k,w in ss],dtype=np.int64)
g=F(sys.argv[1]) if len(sys.argv)>1 else F('11899/50000')
assert F('.237')<=g<=F('.239')
@lru_cache(None)
def options(al):
    pairs=[]; mm=g
    aa=fl(al)
    k=K[:,:,0]*aa//W-K[:,:,1]
    fup=(PROD*(W-np.maximum(k.max(axis=1),0))+W-1)//W
    for pos in np.flatnonzero(fup>fl(g)):
        f=F(int(fup[pos]),W)
        if f<=g: continue
        pairs.append((f,ss[pos][2]));mm=max(f,mm)
    pairs.sort();fs=[f for f,_ in pairs]
    pref=[F(0)]
    for f,w in pairs:pref.append(max(pref[-1],(f-g)*w))
    suf=[F(0)]*(len(pairs)+1)
    for i in range(len(pairs)-1,-1,-1):suf[i]=max(suf[i+1],pairs[i][1])
    return mm,fs,pref,suf
table=[0]*8
worst=None
def check(al,ar,ml,mr,dep):
    global worst
    mm,fs,pref,suf=options(al)
    mr=min(mr,mm)
    if ml>=mr and (ml>mr or mr<=g):return True
    k=bisect_left(fs,mr)
    beta=max(pref[k],(mr-g)*suf[k])
    # Interior deficit from precisely the original repaired estimate; y monotonic on these ranges.
    e=beta*(1+(2*ar+beta)/(g+ar*(2*ar+g+beta)/(1-ar)))
    U=2*ar+e
    assert ar<=F('.19') and beta<=F('.024') and U<F('.44') and e<F('.06')
    if U<F('.3') and integrand_upper(U,e)<4*ml:
        table[0]+=1;return True
    for j,n in enumerate((6,12,24,48)):
        if j and dep<2 and mr-ml>F('.00015'):break
        b=hex_upper(2*al+e,U,e,n)
        if b<4*ml:
            table[j+1]+=1
            gap=b-4*ml
            worst=gap if worst is None else max(worst,gap)
            return True
    if dep==17:
        table[7]+=1
        print('FAIL',float(al),float(ar),float(ml),float(mr),float(b-4*ml),flush=True)
        return False
    if (ar-al)>2*(mr-ml):
        mid=(al+ar)/2
        return check(al,mid,ml,mr,dep+1) and check(mid,ar,ml,mr,dep+1)
    mid=(ml+mr)/2
    return check(al,ar,ml,mid,dep+1) and check(al,ar,mid,mr,dep+1)
assert options(F(".19"))[0]==g
for j in range(190):
    al,ar=F(j,1000),F(j+1,1000)
    for k in range(26):
        ml=g+F(k,2000)
        mr=min(ml+F(1,2000),F(1,4))
        if ml>mr:break
        if not check(al,ar,ml,mr,0):sys.exit(1)
    if j%20==0:print('progress',j,table,flush=True)
print('VERIFIED',g,table, 'worst accepted polygon gap',worst,flush=True)
