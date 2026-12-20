"""Check the seven clock tables for the R intervals of Section 8."""
import json, sys, traceback
import upstream
from fractions import Fraction as Q
from multiprocessing import get_context
from hashlib import sha256
from os import sched_getaffinity, write
import check_core as C
import verify_price as V
from verify_price import scale as D, down, up, rational, entropy
if not __debug__: raise SystemExit('Enable assertions')
unit=10**11
def val(i):return Q(i,unit)
offset=[Q(i,10**6) for i in [0,0,15,15,-15,-15,0,0]]
assert offset[2]==offset[3] and offset[4]==offset[5] and offset[6]==offset[7]
assert 16*offset[1]+offset[2]+offset[4]+2*offset[6]==0

def setup():
    global lib,spec,plain
    book=upstream.tables()
    spec,lib=book.strips,book.raw
    grid=upstream.location()/'data'/'dm42a255.json'
    V.Y=list(map(val,json.loads(grid.read_text('ascii'))['grid']))
    V.checkgrid(V.Y)
    V.HY=V.upper(V.Y)
    V.theta=C.theta
    V.alpha=Q('.18')
    V.delta=0
    assert (V.s,V.p)==(C.s,1-C.s) and V.s*V.neglog(V.s)[1]+V.p*V.neglog(V.p)[1]<Q('.675')
    plain=sorted(tuple(val(r[t]) for t in ('lo','hi','base','tilt')) for d in spec['plain'].values() for r in d['rows'])
    assert [Q('.49')]+[r[1] for r in plain]==[r[0] for r in plain]+[Q('.70')]
    assert all(l<h and t>=0 for l,h,b,t in plain)

def mesh(first):
    v,*grid=first.split()
    assert v=='V'
    knots=[rational(int(x)) for x in grid]
    V.checkgrid(knots)
    V.nodes=[(down(x),down(V.u(x)),down(entropy(x)),up(t),V.logpair(down(x)) if 0<x<1 else None) for x,t in zip(knots,V.upper(knots))]
    V.HV=[[down(entropy(y*x)) for x in knots] for y in V.Y]

def initialize(raw,idx,row):
    n,N,k=map(int,raw[0].split())
    assert N==n*(n-1)//2 and 0<=idx<k and len(raw)==3+3*N+6*k
    assert list(map(val,map(int,raw[1].split())))==[C.B,C.s]
    X=[10*int(x) for x in raw[2].split()]
    assert len(X)==n
    V.checkgrid([rational(x) for x in X])
    C.X,C.m=X,n
    C.H=[down(entropy(rational(x))) for x in X]
    pos=3+3*N+6*idx
    assert list(map(int,raw[pos].split()))[:2]==[row['lo'],row['hi']]
    shifts=list(map(int,raw[pos+5].split()))
    assert len(shifts)==N
    C.CORNERS=[]
    rect=0
    for i in range(n-1):
        for j in range(i,n-1):
            t=[(int(x)+shifts[rect])*10 for x in raw[3+3*rect].split()]
            assert len(t)==4
            rect+=1
            for a in (i,i+1):
                for b in (j,j+1):
                    x,y=X[a],X[b]
                    L=(t[0]*x+t[2]*(D-x))*y+(t[1]*x+t[3]*(D-x))*(D-y)
                    C.CORNERS.append((a,b,2*L))
    assert rect==N

def checkone(job):
    j,stem,idx,tag=job
    label='R'+str(j)
    try:
        table=spec[label][stem]
        assert table['marked']
        row=table['rows'][idx]
        V.clock(j)
        V.l=val(row['lo'])
        V.h=min(val(row['hi']),Q('.70') if j==1 else Q('.675'))
        assert V.l<V.h and V.theta>=V.xi
        C.plain=min(base-tilt*min(V.h,h) for l,h,base,tilt in plain if h>V.l and l<V.h)
        raw=lib[label+'-'+stem+'.txt']
        initialize(raw,idx,row)
        proof=witness[tag]
        lines=iter(proof.decode().splitlines())
        assert next(lines)==header
        out=list(map(C.check,C.read_tasks(lines)))
        score,(a,b),_=min(out)
        margin=score-C.target*V.h-offset[j]
        rate=(score-offset[j])/V.h
        write(1,(" ".join(map(str,(tag,sha256(proof).hexdigest(),'bands',len(out),'corners',len(out)*len(C.CORNERS),
              'mixed',sum(v[2] for v in out),'b',a,b,'rate',down(score/V.h),
              'adjusted',down(rate),'slack',down(margin))))+"\n").encode())
        assert margin>=0,(tag,margin)
        return tag,len(out),len(out)*len(C.CORNERS),sum(v[2] for v in out),down(rate),down(margin)
    except Exception:
        print('ERROR',tag,traceback.format_exc(),flush=True)
        return None

def run(part):
    global witness,header
    assert part in (1,2)
    js=[1] if part==1 else list(range(2,8))
    jobs=[]
    for j in js:
        label='R'+str(j)
        intervals=[]
        for stem,t in spec[label].items():
            for idx,row in enumerate(t['rows']):
                intervals.append((val(row['lo']),val(row['hi'])))
                jobs.append((j,stem,idx,f'{label}-{stem}-{idx}'))
        intervals.sort()
        assert [Q('.58')]+[h for l,h in intervals]==[l for l,h in intervals]+[Q('.70')]
    assert len(jobs)==(31 if part==1 else 180)
    folder=C.root/'data'/f'clock{part}'/'batch'
    witness={f.name:f.read_bytes() for f in folder.iterdir()}
    assert sorted(witness)==sorted(t[-1] for t in jobs)
    header=next(iter(witness.values())).split(b'\n',1)[0].decode()
    mesh(header)
    print('Offsets in millionths',[o*10**6 for o in offset[1:]],flush=True)
    with get_context('fork').Pool(min(len(jobs),len(sched_getaffinity(0))),maxtasksperchild=6) as pool:
        out=list(pool.imap_unordered(checkone,jobs))
    assert None not in out
    for j in js:
        partrows=[r for r in out if r[0].startswith(f'R{j}-')]
        print('SUMMARY',j,len(partrows),'min adjusted rate',min((r[4],r[0]) for r in partrows),
              'min slack',min((r[5],r[0]) for r in partrows))
    print('PASS',len(out),'strips',sum(x[1] for x in out),'bands',sum(x[2] for x in out),'corners',sum(x[3] for x in out),'mixed tests')
if __name__=='__main__':
    setup()
    for part in (list(map(int,sys.argv[1:])) or [1,2]):run(part)
