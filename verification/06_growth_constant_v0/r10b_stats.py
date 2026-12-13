from r10b_arb import mp,m,u,values
from pathlib import Path
from r9b_cert import run
v,c,d,y,_,_,L=values(m,u)[2:]
K=mp.ellipk(m*m)
E=mp.ellipe(m*m)
for group in ([1,mp.pi,mp.pi**2,mp.log(2),mp.catalan,mp.gamma(mp.mpf(1)/4)],
              [1,mp.ellipk(mp.mpf('.5')),mp.ellipe(mp.mpf('.5')),mp.pi,mp.log(2)],
              [1,K,E,K*K,E*E,mp.pi],
              [1,mp.pi**2,mp.log(2)**2,mp.catalan,mp.gamma(mp.mpf(1)/4)**4/mp.pi**2],
              [v**i for i in range(6)]):
    a=[v**6]+group if group[-1]==v**5 else [v]+group
    print('pslq',mp.pslq(a,tol=mp.mpf('1e-115'),maxcoeff=10**8,maxsteps=5000),flush=True)
p=Path(__file__).resolve().parent
data={1:mp.mpf(1)}
for k in range(2,118):
    x,bad,z=run(k,[],False)
    assert not bad and x==z
    data[k]=mp.mpf(x)/10**24
for line in (p/'r9b_pass.txt').read_text().splitlines():
    k,h,x,flag,*_=line.split()
    assert flag=='PASS' and int(k) not in data
    data[int(k)]=mp.mpf(x)/10**24
assert set(data)==set(range(1,401))
data[401]=mp.mpf('293.273846353898754810139691')
for row in (p/'r10b_extend.txt').read_bytes().decode('utf-16' if (p/'r10b_extend.txt').read_bytes().startswith(b'\xff\xfe') else 'utf8').splitlines():
    if row.endswith('PASS'):data[int(row.split()[0])]=mp.mpf(row.split()[-2])/10**24
data[500]=mp.mpf('365.240289488613260611257463')
data[501]=mp.mpf('366.367628738968982277768457')
for lo,hi in [(1,117),(118,233),(234,235),(236,320),(321,360),(361,381),(382,400),(401,1000)]:
    for a in [0,1]:
        ks=sorted(k for k in data if lo<=k<=hi and k%2==a)
        if not ks:continue
        r=[data[k]-k*v+L*mp.log(k) for k in ks]
        print(ks[0],ks[-1],len(r),*(float(x) for x in [min(r),max(r),sum(r)/len(r)]))
for k in sorted(data):
    if k>=400 or k in (118,119,200,201,300,301,399):
        print(k,float(data[k]-k*v),float(data[k]-k*v+L*mp.log(k)))

