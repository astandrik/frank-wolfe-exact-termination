"""Negative controls for the versioned release. No Lean compilation."""
import json, hashlib, tempfile, subprocess, sys
from pathlib import Path
if not __debug__: raise SystemExit("Assertions required")
root=Path(__file__).resolve().parents[1]
sha=lambda b:hashlib.sha256(b).hexdigest()
src={p.relative_to(root).as_posix():p.read_bytes() for p in root.rglob('*') if p.is_file()}
mutations=[
    ('baseline',None,None,None,True),
    ('unlisted','extra.txt','','unregistered',False),
    ('bad-replay-code','evidence/Run.json','"Replay": 0','"Replay": 1',False),
    ('shifted-bound','evidence/Types.log','↑T + 2 ≤ 4 * d ^ 2 / η ∧','↑T + 3 ≤ 4 * d ^ 2 / η ∧',False),
    ('build-error','evidence/Build.log','Build completed successfully','error: synthetic example',False),
    ('wrong-target','checks/declarations.json','"FW.Exposes.contract"','"FW.Exposes.bogus"',False),
    ('wrong-table','exact-termination.tex','&695&1389','&695&1390',False),
    ('source-slice','lean/Pairs.lean','theorem two_horizons (fin','theorem two_horizons (hidden : False) (fin',False),
    ('incorrect-count','evidence/Replay.log','28308 declarations','0 declarations',False),
    ('unexpected-axiom','evidence/Axioms.log','propext','AnotherName',False),
    ('step-path','evidence/Replay.log',' -> FW.problem_of_smooth ->',' -> FW.bogus ->',False),
    ('stored-type','evidence/Types.log','A.Finite →','A.Finite → False →',False),
    ('nonindexed-definition','lean/Vertex.lean','start : x 0 ∈ convexHull ℝ A','start : x 0 ∈ convexHull ℝ A ∧ False',False),
]
runs=[]
for name,f,a,b,expect in mutations:
    with tempfile.TemporaryDirectory(prefix='fw-relative-') as t:
        dest=Path(t)
        for rel,body in src.items():
            p=dest/rel
            p.parent.mkdir(exist_ok=True,parents=True)
            p.write_bytes(body)
        if f is not None:
            p=dest/f
            if name=='unlisted':p.write_text(b)
            else:
                s=p.read_text()
                assert a in s,(a,f)
                p.write_text(s.replace(a,b,1))
                (dest/'SHA256SUMS').write_text(''.join(sha((dest/rel).read_bytes())+'  '+rel+'\n' for rel in sorted(src) if rel!='SHA256SUMS'))
        assert all((dest/n).read_bytes()==d for n,d in src.items() if n.endswith('.py'))
        matches=src=={f.relative_to(dest).as_posix():f.read_bytes() for f in dest.rglob('*') if f.is_file()}
        assert matches==(name=='baseline')
        def check(args,expected):
            r=subprocess.run([sys.executable,'-IB','-Werror','checks/verify.py',*args],cwd=dest,capture_output=True,text=True,timeout=60)
            assert (not r.returncode)==expected,(name,r.returncode,r.stderr[-260:])
            if not expected:
                assert 'AssertionError' in r.stderr and not r.stdout,(name,r.stderr[:120])
            return not r.returncode
        item={'test':name,'externally_identical':matches,'offline_pass':check([],expect)}
        runs.append(item)
assert len(runs)==13 and sum(i['offline_pass'] for i in runs)==1
print(json.dumps(runs,indent=2))
