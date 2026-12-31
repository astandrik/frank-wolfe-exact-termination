"""Checks for the versioned release. This program never installs anything or compiles Lean.

The default mode checks consistency only. It is not authentication. A regenerated
file list (or a changed program) cannot be trusted without an external pin.
Use verify.sh for a fresh compilation and verification in a separate directory.
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,json,os,re,subprocess,sys
if not __debug__: raise SystemExit('Assertions must be enabled.')
root=Path(__file__).resolve().parents[1]
paper=root/'exact-termination.tex'
proofs=root/'lean'
evidence=root/'evidence'
checks=root/'checks'
expected={'Classical.choice','propext','Quot.sound'}
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def clean_inventory():
    assert not any(f.is_symlink() for f in root.rglob('*'))
    actual={f.relative_to(root).as_posix():sha(f) for f in root.rglob('*') if f.is_file()
            and f!=root/'SHA256SUMS'}
    listed={}
    for line in (root/'SHA256SUMS').read_text().splitlines():
        v,name=line.split('  ',1)
        assert name not in listed
        listed[name]=v
    assert set(actual)==set(listed),('file list',sorted(set(actual)^set(listed)))
    for f,h in listed.items():assert actual[f]==h,('digest',f)
    return len(actual)

def sources():
    targets=(checks/'targets.txt').read_text().splitlines()
    wanted=(checks/'paths.txt').read_text().splitlines()
    assert len(targets)==len(set(targets))==92
    assert len(wanted)==len(set(wanted))==54
    assert re.findall(r'^#check @([\w.]+)$',(checks/'Types.lean').read_text(),re.M)==targets
    assert re.findall(r'^#print axioms ([\w.]+)$',(checks/'Axioms.lean').read_text(),re.M)==targets
    audit=(checks/'Replay.lean').read_text()
    assert re.findall(r'`([\w.]+)',audit.split('def targets : List Name :=')[1].split('def dependencies')[0])==targets
    assert re.findall(r'\(`([\w.]+), `([\w.]+)\)',audit)==[tuple(x.split()) for x in wanted]
    assert len(re.findall('^example ',(checks/'Contracts.lean').read_text(),re.M))==16
    decl={}
    for file in sorted(proofs.glob('*.lean')):
        raw=file.read_text()
        assert not re.search(r'\b(?:sorry|admit|sorryAx|unsafe|partial|axiom|implemented_by|extern|native_decide)\b',raw)
        # Specific to this snapshot's small, conventional namespace structure.
        ns=[]
        lines=raw.splitlines(keepends=True)
        for i,l in enumerate(lines):
            space=re.match(r'^namespace ([\w.]+)',l)
            if space:ns.append(space[1])
            if l.startswith('end '):
                assert ns.pop()==l.strip().split()[1],file
            d=re.match(r'^(?:@\[[^\]]+\] )?(theorem|lemma) ([\w.]+)',l)
            if not d:continue
            nm='.'.join(ns+[d[2]])
            if nm not in targets:continue
            assert nm not in decl,nm
            j=i+1
            while j<len(lines) and (not lines[j].strip() or lines[j].startswith((' ','|'))):j+=1
            while j>i+1 and not lines[j-1].strip():j-=1
            decl[nm]=dict(file=file.name,start=i+1,end=j,
                sha256=hashlib.sha256(''.join(lines[i:j]).encode()).hexdigest())
        assert not ns,file
    assert set(decl)==set(targets), sorted(set(targets)-set(decl))
    return decl
def logs(d):
    targets=(checks/'targets.txt').read_text().splitlines()
    papers={p.stem for p in proofs.glob('*.lean')}
    assert len(papers)==15
    def one(k):
        s=(d/(k+'.log')).read_text()
        assert not re.search(r'error:|warning:|PANIC at|uncaught exception|sorryAx',s,re.I),k
        return s
    build=one('Build')
    assert 'Build completed successfully' in build and 'All targets up-to-date' in build
    built=re.findall(r'\bBuilt (\w+)(?:\s|$)',build)
    assert set(built)>=papers, sorted(papers-set(built))
    assert one('Contracts')==''
    mods=one('Modules').splitlines()
    assert sorted(mods)==sorted('replaying '+k for k in papers)
    ty=one('Types')
    assert re.findall(r'^@?([\w.]+) :',ty,re.M)==targets
    assert ty==(evidence/'Types.log').read_text()
    txt=one('Axioms');pos=0
    for nm in targets:
        m=re.compile(r"\s*'([^']+)' depends on axioms:\s*\[([^\]]*)\]").match(txt,pos)
        assert m and m[1]==nm,nm
        ax=[s.strip() for s in m[2].split(',')]
        assert len(ax)==len(expected) and set(ax)==expected
        pos=m.end()
    assert not txt[pos:].strip()
    lines=one('Replay').splitlines()
    for a,b in (x.split() for x in (checks/'paths.txt').read_text().splitlines()):
        p=lines.pop(0).split(' -> ')
        assert p[0]==a and p[-1]==b and len(p)>=2
    assert lines[:3] and set(lines[:3])=={'axiom '+s for s in expected}
    assert lines[3]=='replaying 28308 declarations into an empty environment'
    assert lines[4:]==['checked '+n for n in targets]+['kernel replay passed']
    assert one('Replay')==(evidence/'Replay.log').read_text()
    return {'named_targets':len(targets),'axioms':sorted(expected),'transitive_declarations':28308,
            'paths':54,'local_modules':len(papers),'contracts_in_external_file':16}

def build_record():
    rec=json.loads((evidence/'Run.json').read_text())
    assert rec['lean_rev']=='b4812ae53eea93439ad5dce5a5c26591c31cb697'
    assert rec['mathlib_rev']=='a592298ec0fdbd7c1d2f1e14915b44441039fbfd'
    assert rec['paper_sha256']==sha(root/'exact-termination.pdf')
    assert rec['tex_sha256']==sha(paper)
    assert rec['exit_codes']=={key:0 for key in ['Build','Current','Contracts','Axioms','Types','Replay','Modules']}
    assert rec['exit_codes'].keys()==rec['timings'].keys()
    assert all(r['wall_s']>0 and r['max_rss_bytes']>0 for r in rec['timings'].values())
    assert rec['records']=={f.name:sha(f) for f in sorted(evidence.glob('*.log'))}
    assert rec['inputs']=={f.relative_to(root).as_posix():sha(f) for f in sorted(root.rglob('*.lean'))}
    assert rec['files']=={f.name:sha(f) for f in (proofs/'lakefile.toml',proofs/'lean-toolchain',proofs/'lake-manifest.json')}
    # Fresh logs are checked against these records, with a dedicated replay in verify.sh.
    return len(rec['records'])

def arithmetic():
    def rerun(program,data):
        p=subprocess.run([sys.executable,'-IB','-Werror',str(checks/program)],capture_output=True,
                         cwd=root,text=True,timeout=90)
        assert p.returncode==0 and not p.stderr,(program,p.stderr[:200])
        actual=json.loads(p.stdout)
        assert actual==json.loads((root/'data'/data).read_text()),data
        return actual
    proc=subprocess.run([sys.executable,'-IB','-Werror',str(checks/'full_step.py')],
                        cwd=root,text=True,capture_output=True,timeout=30)
    assert proc.returncode==0 and not proc.stderr and 'strict violation without the offset' in proc.stdout
    tie=subprocess.run([sys.executable,'-IB','-Werror',str(checks/'tie.py')],
                       cwd=root,text=True,capture_output=True,timeout=30)
    assert tie.returncode==0 and not tie.stderr and 'T=1 or infinite' in tie.stdout
    d=rerun('tetrahedron.py','tetrahedron.json')
    z=rerun('trace.py','trace.json')
    times={v['k']:v['T'] for v in d['cases']}
    assert sorted(times)==list(range(4,33))+[40,64,80,96,128,160,192,224,256,384,512,768,1024]
    assert all(r['strictly_selected'] for r in d['cases'])
    assert len(times)==len(d['cases'])==42 and len(d['direct_fraction_checks'])==6
    for k,pts in z['relative_q'].items():
        assert len(pts)==times[int(k)]+1 and pts[0]==[z['scale']]*2 and pts[-1]==[0,0]
        assert all(l<=u and u-l<=2 for l,u in pts)
    s=paper.read_text()
    assert all(r'\includegraphics' in s and '{figs/'+f+'.pdf}' in s for f in ['times','layers'])
    entries=s.split(r'\label{tab:lean}')[1].split(r'\end{tabular}')[0].splitlines()
    decl=json.loads((checks/'declarations.json').read_text())
    active=[line.split(r'\coderef')[1:] for line in entries if r'\coderef' in line]
    for row in active:
        mod=row[0].split('}')[0].strip('{')+'.lean'
        assert len(row)>1
        for item in row[1:]:
            tail=item.split('}')[0].strip('{').replace(r'\_','_')
            assert len([d for d,a in decl.items() if a['file']==mod and
                        (d==tail or d.endswith('.'+tail))])==1,(mod,tail)
    assert sum(len(r)-1 for r in active)==23
    labels=re.findall(r'\\label\{([^}]+)\}',s)
    assert len(set(labels))==len(labels) and set(re.findall(r'\\(?:eq)?ref\{([^}]+)\}',s))<=set(labels)
    assert set(re.findall(r'\\cite(?:\[[^]]+\])?\{([^}]+)\}',s))==set(re.findall(r'\\bibitem\{([^}]+)\}',s))
    def row(key):
        v=next(x for x in s.splitlines() if x.startswith('$'+key+'$ &'))
        return [int(x.strip().rstrip('\\')) for x in v.split('&')[1:]]
    exponents=row('k')
    assert exponents==[4,8,16,32,64,128,256,512,1024]
    assert [times[k] for k in exponents]==row('T')
    assert times[4]==6 and times[32]==43 and times[1024]==1389
    # The comparison triangle in Section 6.
    a=Q(1,64);D2=4+a*a;eta=a*a/(1+a*a);V=1+a*a
    assert 4*D2/eta==65556+Q(1,1024) and V/a==64+Q(1,64)
    assert r'65\,554' in s and r'gives $64$' in s
    return {'first_times':len(times),'direct_controls':len(d['direct_fraction_checks']),
            'relative_error_traces':len(z['relative_q']),'table_cells':len(exponents)}
if __name__=='__main__':
    assert len(sys.argv)<=2
    n=clean_inventory()
    assert build_record()==6
    assert sources()==json.loads((checks/'declarations.json').read_text())
    d=Path(sys.argv[1]) if len(sys.argv)==2 else evidence
    r=logs(d)
    r.update(arithmetic())
    print(json.dumps({'files':n,**r},sort_keys=True))
    if len(sys.argv)==1:print('OFFLINE ONLY: file consistency, stored receipts and new finite calculations. Lean was not run.')
    else:print('The supplied run logs agree with the signatures and kernel replay in this version.')
