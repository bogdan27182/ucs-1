"""Verify further M intervals using the same joint price comparison as on R."""
import sys, traceback
from hashlib import sha256
from fractions import Fraction as Q
from multiprocessing import get_context
from os import sched_getaffinity, write
import check_clocks as T
import check_core as C
import verify_price as V
from verify_price import down
if not __debug__: raise SystemExit('Enable assertions')
pins={'low39':'728ce6e75ae816e53e646da6e17637ac3fede6c1eb940d9d1f0c549e1539c2fc',
      'new47':'25a421f998ae071a58376c055d3598b3c8e9ccc48ce696d2935c222b02cc5d2a',
      'high':'b20150751ff95050bc20a47e6cf671488e012eafe06bf81392c97aa966fbcda4'}
def runone(tag):
    try:
        parent,*piece=tag.split('~')
        table,st,index=parent.split('-')
        assert table=='M'
        idx=int(index)
        tab=T.spec[table][st]
        row=tab['rows'][idx]
        V.clock(0)
        V.l,V.h=T.val(row['lo']),T.val(row['hi'])
        owner,a,l,h,_=data[tag+'.info'].decode().split()
        if piece:
            assert [l,h]==piece and V.l<=Q(l)<Q(h)<=V.h
            V.l,V.h=map(Q,piece)
        assert (Q(l),Q(h))==(V.l,V.h) and V.l<V.h
        V.alpha=Q(a)
        assert V.alpha>=0
        marked=tab['marked']
        if owner in extra:
            # Constant marks give a common (5.2) bound in both experiments.
            marked=not extra[owner][1]
        C.w=1-C.G/Q('.13507492448') if marked else 0
        C.gm=C.G/(1-C.w)
        if marked:
            assert V.l>=Q('.49')
            C.plain=min(base-tilt*min(V.h,h) for l,h,base,tilt in T.plain if h>V.l and l<V.h)
        else:C.plain=0
        if owner=='orig':
            raw=T.lib[table+'-'+st+'.txt']
            T.initialize(raw,idx,row)
        else:
            if owner in pins:
                assert marked==(owner=='high')
                src=(C.root/'data'/'templates'/(owner+'_sheet.txt')).read_bytes()
                assert sha256(src).hexdigest()==pins[owner]
            else:
                src,isplain=extra[owner]
                assert isplain==(not marked)
            raw=src.decode().splitlines()
            # Discard the source interval. The (5.1) comparison uses only shifted L,f,W.
            # The replacement interval and all (5.2) multipliers are checked from scratch.
            a,b,_=map(int,raw[-6].split())
            T.initialize(raw,0,dict(lo=a,hi=b))
        proof=data[tag]
        it=iter(proof.decode().splitlines())
        assert next(it)==header
        out=list(map(C.check,C.read_tasks(it)))
        z,(a,b),_=min(out)
        rate=down(z/V.h)
        write(1,(" ".join(map(str,(tag,owner,V.alpha,V.l,V.h,sha256(proof).hexdigest(),'bands',len(out),'corners',len(out)*len(C.CORNERS),
              'mixed',sum(v[2] for v in out),'b',a,b,'rate',rate)))+"\n").encode())
        assert z>=V.h*C.target
        return tag,len(out),len(out)*len(C.CORNERS),sum(v[2] for v in out),rate
    except Exception:
        print('ERROR',tag,traceback.format_exc(),flush=True)
        return None

def run(name):
    global data,header,extra
    folder=C.root/'data'/name
    data={p.name:p.read_bytes() for p in (folder/'mproof').iterdir()}
    extra={}
    for path in (folder/'lib').glob('M-*_sheet.txt'):
        owner=path.name.removesuffix('_sheet.txt')
        prefix,stem,idx=owner.split('-')
        assert prefix=='M' and owner not in extra and idx.isdigit()
        source=T.spec['M'][stem]
        extra[owner]=(path.read_bytes(),not source['marked'])
    jobs=sorted(t for t in data if not t.endswith('.info'))
    assert sorted(data)==sorted(jobs+[j+'.info' for j in jobs])
    # Libraries are checked together once after all interval data are parsed.
    for key,(content,isplain) in extra.items():
        libraries[(sha256(content).hexdigest(),isplain)]=(content,isplain)
    header=data[jobs[0]].split(b'\n',1)[0].decode()
    T.mesh(header)
    with get_context('fork').Pool(min(len(jobs),len(sched_getaffinity(0))),maxtasksperchild=5) as pool:
        out=list(pool.imap_unordered(runone,jobs))
    assert None not in out
    print('PASS',len(out),'strips',sum(x[1] for x in out),'bands',sum(x[2] for x in out),'corners',sum(x[3] for x in out),'mixed tests','min rate',min((x[4],x[0]) for x in out))
    parents={}
    for job in jobs:
        parent=job.split('~')[0]
        _,a,l,h,_=data[job+'.info'].decode().split()
        parents.setdefault(parent,[]).append((Q(l),Q(h)))
    for parent,pieces in parents.items():
        _,st,i=parent.split('-')
        row=T.spec['M'][st]['rows'][int(i)]
        pieces.sort()
        assert [T.val(row['lo'])]+[h for l,h in pieces]==[l for l,h in pieces]+[T.val(row['hi'])]
    return set(parents)
if __name__=='__main__':
    T.setup()
    assert len(sys.argv)==1
    done=set()
    libraries={}
    for key,pin in pins.items():
        content=C.load('data/templates/'+key+'_sheet.txt',pin)
        libraries[(pin,key!='high')]=(content,key!='high')
    for i in range(1,11):
        part=f'm{i}'
        covered=run(part)
        assert done.isdisjoint(covered)
        done.update(covered)
    catalog={f'M-{name}-{i}' for name,tab in T.spec['M'].items() for i in range(len(tab['rows']))}
    assert done<=catalog and len(catalog)==77
    assert done==catalog
    print('PASS  all 77 M intervals for (5.2) and the mask prices',flush=True)
    import pairs
    pairs.main({'library%03d'%i:val for i,(_,val) in enumerate(sorted(libraries.items()))})
    print('PASS  M complete',flush=True)
