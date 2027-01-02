"""Exact replay of the bundled rational pinned certificate."""
from pathlib import Path
import json
import sympy as s

def read_matrix(rows):
    return s.Matrix([[s.Rational(x) for x in row] for row in rows])

with Path(__file__).with_name("pinned.json").open() as f:
    data=json.load(f)
Zc,Z,V=(read_matrix(data[k]) for k in ("Zc","Z","V"))
X=[read_matrix(x) for x in data["X"]]
mon=[tuple(row) for row in data["mon"]]
D=data["D"]
def coeff(a):
    return {(0,0,0):1,(2,0,0):1,(0,2,0):1,(0,0,2):1,
            (1,0,0):4,(1,1,0):4,(0,1,1):4,(0,0,1):-4}.get(a,0)
assert len(set(mon))==35 and all(min(a)>=0 and sum(a)<=4 for a in mon)
assert mon[0]==(0,0,0) and all(sum(a)<=3 for a in mon[:20]) and all(sum(a)<=2 for a in mon[:10])
for k in range(3):
    assert D[k]==[mon.index(tuple(u+(i==k) for i,u in enumerate(a))) for a in mon[:20]]
def pd(Q):
    assert Q==Q.T and all(t.is_Rational for t in Q)
    W=Q.copy()
    for j in range(Q.rows):
        p=W[j,j]; assert p>0
        for k in range(j+1,Q.rows):
            for l in range(j+1,Q.rows):
                W[k,l]-=W[k,j]*W[j,l]/p
p=s.Matrix([coeff(a) for a in mon])
P=-p*p.T
P[0,0]+=s.Rational(448,3)
assert len(X)==len(D)==3
assert all(Q.shape==(20,20) and all(t.is_Rational for t in Q) for Q in X)
assert Z.shape==(35,35) and V.shape==(35,27) and Zc.shape==(27,27)
assert Z==Z.T and Zc==V.T*Z*V
for Q,d in zip(X,D):
    pd(Q)
    for i in range(20):
        for j in range(20):
            P[i,j]-=Q[i,j];P[d[i],d[j]]+=Q[i,j]
assert Z==P
w=(2+s.I*s.sqrt(5))/3
E=[]
for signs, exponents in [([1,-1,-1],[1,1,0]),([-1,-1,-1],[0,1,1]),
                        ([1,1,-1],[0,1,1]),([1,1,1],[1,1,0])]:
    z=[a*w**j for a,j in zip(signs,exponents)]
    vals=[s.expand(s.prod(t**k for t,k in zip(z,a))) for a in mon]
    value=s.expand((p.T*s.Matrix(vals))[0])
    assert s.expand(value*s.conjugate(value))==s.Rational(448,3)
    E.extend([s.Matrix([s.re(v) for v in vals]),s.Matrix([s.im(v)/s.sqrt(5) for v in vals])])
E=s.Matrix.hstack(*E)
assert Z*E==s.zeros(35,8)
assert E.T*V==s.zeros(8,27) and E.rank()==8 and V.rank()==27
pd(Zc)
G=read_matrix(data["G"])
assert G.shape==(20,20) and G[0,0]==100000
pd(G)
D3=[[mon[:20].index(mon[j]) for j in row[:10]] for row in D]
for row in D3: pd(G[:10,:10]-G.extract(row,row))
p3=p[:20,0]
val=(p3.T*G*p3)[0]/100000
assert val==s.Rational(15128787,100000) and val>s.Rational(448,3)
print("Verified: scalar contact and level-four dual 448/3; level-three primal 15128787/100000.")
