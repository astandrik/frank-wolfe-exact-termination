"""Exact first times and outward enclosures of the plotted relative errors."""
from pathlib import Path
import json, runpy

if not __debug__:
    raise RuntimeError('Enable assertions')
here=Path(__file__).resolve().parent
check=runpy.run_path(str(here/'tetrahedron.py'))
data=json.loads((here.parent/'data/tetrahedron.json').read_text())
out={}
for k in (4,8,16,32):
    history=[]
    measured=check['verified'](k,history)
    assert measured==next(c for c in data['cases'] if c['k']==k)
    assert len(history)==measured['T']+1 and history[-1]==[0,0]
    a,b=history[-2]
    assert (a*14)*2**k>=10**10*(9*2**k-56)
    assert (b*14)*2**k<=10**10*(9*2**k+56)
    out[k]=history
print(json.dumps({'scale':10**10,'relative_q':out},indent=2))
