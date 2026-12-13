"""Exact dual check for each printed Powell vector at the certified B_s."""
from r8d_exact import S,Q,data,Path,json
here=Path(__file__).resolve().parent
def read(name):
    raw=(here/name).read_bytes()
    return raw.decode('utf-16' if raw.startswith(b'\xff\xfe') else 'utf8').splitlines()
radii={s:Q(r) for s,r,*_ in (json.loads(l) for l in read('r8d_run.txt') if l.startswith('['))}
def check(x):
    s=len(x)
    I=[0,*data[s][0]]
    a=[S.Integer(1)]+[S.Integer(0)]*max(I)
    for q in x:
        assert 0<q<1
        for j in range(1,len(a)):a[j]+=q*a[j-1]
    Y=sum(t/(1-t) for t in x)
    V=sum(t/(1-t)**2 for t in x)
    vals=[]
    for omit in I:
        mat=S.Matrix([[1,j]+[a[k-j] if k>=j else 0 for k in I if k!=omit] for j in range(s+1)])
        rhs=S.Matrix([j*j for j in range(s+1)])
        sol=mat.inv()*rhs
        assert mat*sol==rhs
        c,d,*u=sol
        if min(u)<0:continue
        def gap(r):return c+d*(r-Y)+V-r-(r-Y)**2
        vals.append(min(gap(radii[s]+k*Q(1,2*10**30)) for k in [-1,1]))
    best=max(vals)
    k=int(S.floor(best*10**20))
    print(s,k,'units of 1e-20')
    assert k>0
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    rows=[json.loads(l[l.index('['):],parse_float=Q) for l in read('r8d_polish.txt') if l.startswith('polish ')]
    assert list(map(len,rows))==[6]*3+[7]*3+[8]*3
    for x in rows:check(x)
