"""Exact one-step and invariant checks for a single point with two outcomes."""
from fractions import Fraction as Q
from itertools import product
if not __debug__:raise SystemExit('Enable assertions.')
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def move(x,v):
    d=sub(v,x);t=max(Q(0),min(Q(1),-dot(x,d)/dot(d,d)))
    return t,tuple(a+t*b for a,b in zip(x,d))
u=(-1,0);w=(1,0);z=(1,1)
V=(u,w,z)
c=(Q(0),Q(0))
assert tuple(Q(a+b,2) for a,b in zip(u,w))==c
eta=min(Q(dot(v,r)**2,dot(r,r)) for v,r in product(V,repeat=2) if dot(v,r)<0)
assert eta==Q(1,2)
p=(-Q(1,2),Q(0))
assert p==tuple(Q(3*a+b,4) for a,b in zip(u,w)) and dot(p,p)<eta
prices=[dot(p,v) for v in V]
assert [v for v,r in zip(V,prices) if r==min(prices)]==[w,z]
assert move(p,w)==(Q(1,3),c)
t,x=move(p,z)
assert t==Q(3,13) and x==(-Q(2,13),Q(3,13))
assert all(v[1]>=0 and dot(v,v)>=1 for v in V)
assert x[1]>0 and dot(x,x)<1
# Inductive invariant: current norm squared is below 1 by line-search monotonicity.
# Hence no full step is possible. A positive second component stays positive
# because every vertex has a nonnegative second component.
print('T=1 or infinite, eta=1/2, t=1/3 or 3/13, second output coordinate strictly positive after z')
