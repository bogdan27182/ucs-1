"""Shared rational parameters and the single-band (5.2) verification."""
from hashlib import sha256
from pathlib import Path
from fractions import Fraction as Q
import verify_price as V
from verify_price import scale as D, down, up, rational, entropy
if not __debug__:raise SystemExit('Enable assertions')
root=Path(__file__).resolve().parent
G,B,s,c=map(Q,('.123628','.765','.5958','.1316'))
theta=Q('.462')
w=1-G/Q('.13507492448')
assert w>=Q('.084745')
gm=G/(1-w)
target=Q('.000344')
def load(name,pin=None):
    raw=(root/name).read_bytes()
    h=sha256(raw).hexdigest()
    if pin:assert h==pin
    print(name,h,flush=True)
    return raw
def check(task):
    head,raw,knots,mults=task
    t,p0,p1,p2,p3=map(rational,knots)
    assert V.half<t<1 and down(t) in X
    assert (p1-p0)*(t-V.half)>=(p2-p1)*V.half
    def cost(x):
        if x<=V.half:return p0+2*x*(p1-p0)
        if x<t:return p1+(x-V.half)*(p2-p1)/(t-V.half)
        return p2+(x-t)*(p3-p2)/(1-t)
    cost.cut=t
    mixed=V.verify_band((head,raw),cost)
    assert len(mults)==1+3*m and min(mults)>=0
    q=mults[0]
    g,A,C=[mults[1+i*m:1+(i+1)*m] for i in range(3)]
    bs=3*B-1+gm*c
    assert max(A)<=D*(bs-gm*V.d)
    def tax(x):
        if not V.d or x>=V.zc:return cost(x)
        ent=0 if x==0 else x*V.neglog(x)[1]+(1-x)*V.neglog(1-x)[1]
        lower=(1-x)*V.neglog(1-V.zc)[0]+x*V.neglog(V.zc)[0]-ent
        return cost(x)-V.d*lower
    budget=[V.floor((bs*rational(h)-gm*tax(rational(x)))*D**3) for h,x in zip(H,X)]
    z=[x-down(s) for x in X]
    h0,h1=down(V.l),down(V.h)
    def loss(i,j):
        return D*(g[i]*z[j]+A[i]*(H[j]-h0)+C[i]*(h1-H[j]))
    vals=(L+budget[i]+budget[j]-2*q*z[i]*z[j]-loss(i,j)-loss(j,i) for i,j,L in CORNERS)
    score=(1-w)*Q(min(vals),2*D**3)+w*plain
    return score,head[:2],mixed
def read_tasks(lines):
    tasks=[]
    for line in lines:
        key,*header=line.split()
        assert key=='B'
        tag,*cost=next(lines).split()
        assert tag=='P'
        tag,*multipliers=next(lines).split()
        assert tag=='A'
        raw={}
        for line in lines:
            if line=='E':break
            i,j,*nums=map(int,line.split())
            raw.setdefault((i,j),[]).append(nums)
        else:raise ValueError('incomplete proof data')
        tasks.append((list(map(int,header)),raw,list(map(int,cost)),list(map(int,multipliers))))
    tasks.sort(key=lambda t:t[0][0])
    assert [0]+[v[0][1] for v in tasks]==[v[0][0] for v in tasks]+[up(V.p)]
    return tasks
