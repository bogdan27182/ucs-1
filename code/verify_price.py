"""Exact lower planes on the mask triangle and posterior price check."""
from fractions import Fraction as Q
from functools import lru_cache
late=False
node=0
def clock(j):
    global node,late,xi,d,f0,zc,ac,tc
    node=j
    late=(j==1)
    assert 0<=j<=7
    zc,ac=(Q('.3'),Q('.0501')) if j%2 else (Q('.475'),Q('.0621'))
    tc=Q(0) if j<=1 else Q('.01206') if j<=3 else Q('-.00884') if j<=5 else Q('-.00161')
    xi=Q('.2') if j in (2,3) else Q('.08') if j in (6,7) else Q(0)
    a=1 if j in (1,4,5) else Q('.5') if j in (6,7) else 0
    f0=a*Q('.1073871')
    d=(5-a)*Q('.1073871') if j>=2 else Q(0)
clock(0)
if not __debug__: raise SystemExit("Enable assertions")
scale=10**12
mult=10**18
def floor(x): return x.numerator//x.denominator
def ceil(x): return -floor(-x)
def up(x): return ceil(x*scale)
def down(x): return floor(x*scale)
def u(x):return min(x,1-x)
def rational(i):return Q(i,scale)
def checkgrid(G):
    assert G==sorted(set(G)) and G[0]==0 and G[-1]==1 and Q(1,2) in G

# For 1 <= x <= 2 the positive series has ratio at most 1/9.
@lru_cache(None)
def log2range(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    n,d=z.numerator,z.denominator
    a,b=mult*n//d,-(-mult*n//d)
    lo=hi=0
    for i in range(1,47,2):
        lo+=2*a//i
        hi+=-(-2*b//i)
        a,b=a*n*n//(d*d),-(-b*n*n//(d*d))
    return lo,hi+-(-9*b//(4*47))

@lru_cache(None)
def neglog(x):
    assert 0<x<=1
    k=0
    while x<Q(1,2):
        x*=2
        k+=1
    a,b=log2range(1/x)
    y,z=log2range(Q(2))
    return Q(a+k*y,mult),Q(b+k*z,mult)
def entropy(x):
    if x==0 or x==1:return Q(0)
    return x*neglog(x)[0]+(1-x)*neglog(1-x)[0]
def tangent(z):
    x=neglog(1-z)[1]
    return (x,neglog(z)[1]-x)
def upper(G):
    H=[Q(0)]*len(G)
    for i in range(len(G)-1):
        a,b=tangent((G[i]+G[i+1])/2)
        for k in (i,i+1):H[k]=max(H[k],a+b*G[k])
    return H

s,p,lam,theta=map(Q,('.5958','.4042','.3102026','.462'))
half=Q(1,2)
@lru_cache(None)
def logpair(n):
    assert 0<n<scale
    return up(neglog(rational(n))[1]),up(neglog(1-rational(n))[1])
# Bound min_beta { L0 beta - t J(1-v,beta) } by a tangent to J at z.
# On each side of the midpoint this minimum plus t h(v) is concave.
# The entropy tangent loss on the mask grid therefore has coefficient r+t.
def plane(i,j,w,raw):
    x=(1-w)*Y[i]+w*Y[j]
    U=(1-w)*u(Y[i])+w*u(Y[j])
    key,D,E,Z=raw
    assert D>=0 and 1<=Z<=scale//2 and abs(x-rational(key))<Q(1,10**9)
    r=theta*x+alpha*(x-U)
    t=(theta-xi)*(1-x)
    F=up(r+t); a=down(t);b=up(t)
    mu=down(1-w);eta=down(w)
    lnZ=logpair(Z)
    # R1 adds nu (1-q) j(v). On the left half, j=h, on the right j is affine.
    jcoef=up(Q('.0225')*(1-x)) if late else 0
    ln2=up(neglog(half)[1])
    best=None
    for k,(v,d,hlo,hhi,logs) in enumerate(nodes):
        term=mu*HV[i][k]+eta*HV[j][k]-F*hhi+a*hlo-D*v
        val=term*scale
        if jcoef:
            val-=jcoef*(hhi*scale if 2*v<=scale else 2*(scale-v)*ln2)
        if d:
            m,n=logs if v<Z else lnZ
            val-=b*n*(scale-v)
            val+=min(0,E*scale-b*m)*d
        best=val if best is None else min(best,val)
    return Q(best,scale**3)+rational(D)*s,rational(E)
def verify_band(block,f):
    head,raw=block
    lo,hi,A,B,n0,w0,n1,w1=map(rational,head)
    assert 0<=lo<hi<=p and min(A,B,w0,w1)>=0 and n0>=n1
    tau=2*p/(2*p+lo+hi)
    assert A==B==0
    atom=[plane(i,i,Q(0),raw[i,i][0]) for i in range(len(Y))]
    endpoints=[]
    for b,n,w in [(lo,n0,w0),(hi,n1,w1)]:
        de=Q('.1073871') if node else 0
        r=Q('1.1316')-theta-lam-alpha*(s-b)+de-f0
        assert r>=0
        cost=(lam-de)*(p*neglog(tau)[1]+b*neglog(1-tau)[1])+d*ac+tc
        if node:
            assert hi<=Q('.24') or lo>=Q('.24')
            z0,a0=(Q('.3'),Q('.0501')) if hi<=Q('.24') else (Q('.475'),Q('.0621'))
            cost+=f0*(p*neglog(1-z0)[1]+b*neglog(z0)[1]-a0)
        U=[-r*h0-cost+n*(b-u(x))+w*(s-x) for x,h0 in zip(Y,HY)]
        V=[v+K-E*b for v,(K,E) in zip(U,atom)]
        assert all(v+f(x)>=0 for v,x in zip(V,Y)),('atom',lo,b)
        endpoints.append((b,U,V))
    mixed=0
    for cut in [f.cut]:
        m=f(cut)
        left=[i for i,x in enumerate(Y) if x<cut]
        right=[i for i,x in enumerate(Y) if x>cut]
        # The slope test checks every pair at once when the individual planes suffice.
        if all(min((m+V[i])/(cut-Y[i]) for i in left)+min((m+V[j])/(Y[j]-cut) for j in right)>=0 for _,_,V in endpoints):continue
        for i in left:
            for j in right:
                w=(cut-Y[i])/(Y[j]-Y[i])
                def chord(v):return (1-w)*v[i]+w*v[j]
                if all(m+chord(V)>=0 for _,_,V in endpoints):continue
                choices=[x for x in raw.get((i,j),[]) if abs(rational(x[0])-cut)<Q(1,10**9)]
                assert choices,('missing plane',lo,i,j,float(cut))
                K,E=plane(i,j,w,choices[0])
                assert all(m+chord(U)+K-E*b>=0 for b,U,_ in endpoints),('mix',lo,i,j,cut)
                mixed+=1
    return mixed
