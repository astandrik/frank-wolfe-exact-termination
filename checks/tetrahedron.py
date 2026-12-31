"""Exact/interval checks of the fixed tetrahedron. Python 3.9+, no external packages.

This is independent of the old rectangle and curve code. A single run produces JSON.
Every interval operation rounds OUTWARDS to a common grid of step 2**(-precision).
Nothing relies on a tolerance for deciding which vertex is chosen.
"""
from fractions import Fraction as F
import json

V = [(0,0,0),(1,2,0),(1,-2,0),(-1,0,1)]
def dot(x,y):
    return sum(u*v for u,v in zip(x,y))

def direct(k):
    e=F(1,2**k)
    x=tuple(a*e for a in (-2,1,3))
    seq=[]
    while x!=V[0]:
        prices=[dot(x,u) for u in V]
        i=prices.index(min(prices))
        assert prices.count(prices[i])==1
        v=V[i]
        q=dot(x,x)
        step=min(F(1),(q-prices[i])/(q+dot(v,v)-2*prices[i]))
        assert 0<step<=1 and (step==1)==(i==0)
        y=tuple(a+step*(b-a) for a,b in zip(x,v))
        assert dot(y,y)<q and dot(y,v)==dot(y,y)
        if i:
            assert i==(2 if len(seq)%2==0 else 1)
            if seq:
                a=-prices[i]
                assert -dot(y,V[3-i])==(3*a-(2+a)*q)/(5+q+2*a)
            else:
                assert -dot(y,V[1])==3*step
        seq.append(i)
        x=y
        assert len(seq)<100
    assert seq[-1]==0
    return len(seq)

def verified(k,history=None):
    prec=5*k+128
    unit=1<<prec
    e=unit>>k
    C=lambda v:(v*unit,v*unit)
    def scale(n,x):return (n*x[0],n*x[1]) if n>=0 else (n*x[1],n*x[0])
    def add(*xs):return sum(a for a,_ in xs),sum(b for _,b in xs)
    def sub(x,y):return x[0]-y[1],x[1]-y[0]
    def mul(x,y):
        p=[a*b for a in x for b in y]
        return min(p)//unit,-((-max(p))//unit)
    def div(x,y):
        assert x[0]>0 and y[0]>0
        return (x[0]*unit)//y[1],-((-x[1]*unit)//y[0])
    def price(x,v):return add(*(scale(vj,xj) for xj,vj in zip(x,v)))
    def norm(x):return add(*(mul(a,a) for a in x))
    x=[(a*e,a*e) for a in (-2,1,3)]
    q0=norm(x)[0]
    idx=0
    while True:
        p=[price(x,a) for a in V]
        i=min(range(4),key=lambda j:p[j][1])
        assert all(p[i][1]<p[j][0] for j in range(4) if i!=j),(k,idx,p)
        q=norm(x)
        assert q[0]>=3*(unit>>(2*k)) and q[1]<=q0
        if history is not None:
            lo=(q[0]*10**10)//q0
            hi=-((-q[1]*10**10)//q0)
            assert hi-lo<=2
            history.append([lo,hi])
        if i==0:
            T=idx+1
            if history is not None:
                history.append([0,0])
            # Certifies that the next step is to 0, so no ambiguous interval test for x=0.
            break
        assert i==(2 if idx%2==0 else 1)
        a=V[i]
        t=div(sub(q,p[i]),add(q,C(dot(a,a)),scale(-2,p[i])))
        assert 0<t[0]<=t[1]<unit
        y=[add(qj,mul(t,sub(C(u),qj))) for qj,u in zip(x,a)]
        assert norm(y)[1]<q[0]
        x=y
        idx+=1
        assert idx<8*k+30
    # Check the proposed two real-valued bounds without using approximate logarithms.
    assert 45*5**(T-2)>=(45+4*2**k)*3**(T-2)
    assert T<3 or 5*5**(T-3)<(5+6*2**k)*3**(T-3)
    return dict(k=k, T=T, bits=prec, strictly_selected=True,
                last_ratio_lower_ppm=(q[0]*10**6)//q0)

def solve():
    cases=[verified(k) for k in list(range(4,33))+[40,64,80,96,128,160,192,224,256,384,512,768,1024]]
    small={k:direct(k) for k in range(4,10)}
    assert all(small.get(r["k"],r["T"])==r["T"] for r in cases)
    return dict(criterion='one minimizing vertex with exact segment search, first hit at 0',
                epsilon='2^(-k)',vertices=V,initial_coefficients=[-2,1,3],cases=cases,
                direct_fraction_checks=small)
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    print(json.dumps(solve(),indent=2))
