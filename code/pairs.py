"""Check each additional (5.1) library in two independent implementations."""
from hashlib import sha256
from pathlib import Path
import upstream
import subprocess as sp,tempfile,os
from concurrent.futures import ThreadPoolExecutor
if not __debug__:raise SystemExit('Enable assertions')
root=Path(__file__).resolve().parent
def read(name):return (root/name).read_bytes()
def digest(buf):return sha256(buf).hexdigest()
def unique(data,plain):
    it=iter(data.decode('ascii').splitlines())
    def row(n):
        nums=list(map(int,next(it).split()))
        assert len(nums)==n
        return nums
    n,m,k=row(3)
    assert n>=2 and k==1 and m==n*(n-1)//2 and row(2)==[76500000000,59580000000]
    X=row(n)
    assert X[0]==0 and X[-1]==10**11 and X==sorted(set(X))
    items=[(row(4),row(4),row(4)) for i in range(m)]
    w=[x for _,_,W in items for x in W]+[0]
    assert -min(w)*max(w)<10**14 and (not plain or set(w)=={0})
    row(3);row(4);row(n);row(n);row(n)
    shifts=row(m)
    assert next(it,None) is None
    return sorted(set(tuple([x+d for x in L]+f+g) for (L,f,g),d in zip(items,shifts)))
def check(tmp,name,data,plain):
    arr=unique(data,plain)
    print(name,digest(data),len(arr),'distinct templates',flush=True)
    n=2
    while n*(n-1)//2<len(arr):n+=1
    N=n*(n-1)//2
    def line(items):return ' '.join(map(str,items))+'\n'
    rows=''.join(map(line,arr))
    header=line([n,N,1])+line([76500000000,59580000000])+line([i*10**11//(n-1) for i in range(n)])
    inp=header+rows+line(arr[0])*(N-len(arr))+line([0]*(7+3*n+N))
    (tmp/name).write_text(inp)
    msg=sp.check_output(['./main',name],cwd=tmp,text=True)
    print(msg.strip(),flush=True)
    assert f': {N*(N+1)//2} pairs,' in msg
    msg=sp.check_output(['./second','0','1'],input='1\n'+name+' '+str(len(arr))+'\n'+rows,cwd=tmp,text=True)
    assert f'PASS part 0/1 pairs {len(arr)*(len(arr)+1)//2}' in msg
    print(msg.strip(),flush=True)
def main(extra):
    a=(upstream.location()/'verify_profile.cpp').read_bytes()
    b=read('ten.c')
    print('Shao–Zhou C++',digest(a),'independent C',digest(b))
    token=b'ENSURE(strips==303);'
    assert b.count(token)==1
    with tempfile.TemporaryDirectory() as di:
        tmp=Path(di)
        (tmp/'main.cpp').write_bytes(a)
        (tmp/'second.c').write_bytes(b.replace(token,b'ENSURE(strips==1);'))
        flags=['-O3','-fsanitize=undefined','-fno-sanitize-recover=all']
        sp.run(['g++','-std=c++17',*flags,'main.cpp','-o','main'],check=True,cwd=tmp)
        sp.run(['gcc','-std=c17',*flags,'-fopenmp','second.c','-lmpfr','-lgmp','-lm','-o','second'],check=True,cwd=tmp)
        n=max(1,len(os.sched_getaffinity(0)))
        workers=min(8,n)
        os.environ['OMP_NUM_THREADS']=str(max(1,n//workers))
        def one(item):
            label,(data,isplain)=item
            check(tmp,label,data,isplain)
        with ThreadPoolExecutor(max_workers=workers) as pool:
            list(pool.map(one,sorted(extra.items())))
        print("PASS  both implementations on",len(extra),"additional libraries",flush=True)
