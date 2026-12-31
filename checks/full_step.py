"""Exact check of the example with a full first step. No numeric tolerances."""
from fractions import Fraction as Q
from itertools import product
if not __debug__:raise SystemExit('Enable assertions.')
u=(-Q(1),Q(4));w=(Q(3,2),Q(4));z=(Q(0),Q(13,3))
v=[u,w,z]; c=(Q(0),Q(4)); start=(Q(1,16),Q(43,10))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def step(p):
    scores=[dot(p,x) for x in v]
    assert scores.count(min(scores))==1
    index=scores.index(min(scores))
    d=sub(v[index],p)
    fraction=max(0,min(-dot(p,d)/dot(d,d),1))
    return index,fraction,tuple(a+fraction*b for a,b in zip(p,d))
weights=[Q(7,200),Q(13,200),Q(9,10)]
assert sum(weights)==1 and min(weights)>0
assert tuple(sum(s[i]*w for s,w in zip(v,weights)) for i in range(2))==start
b=dot(c,c)
assert dot(c,u)==dot(c,w)==b and dot(c,z)>b
assert tuple(Q(3,5)*a+Q(2,5)*b for a,b in zip(u,w))==c
assert dot(start,u)==Q(1371,80)>dot(u,u)
assert step(start)==(0,1,u) and u!=c and start!=c
assert step(u)==(1,Q(2,5),c)
tight=[t for t in v if dot(c,t)==b]
delta=min(b-dot(x,y) for x,y in product(tight,repeat=2) if dot(x,y)<b)
V=max(dot(y,y) for y in v)-b
assert delta==Q(3,2) and V==Q(25,9) and 2*delta>V>=delta
print('First time 2, delta =',delta,'V =',V,'strict violation without the offset')
