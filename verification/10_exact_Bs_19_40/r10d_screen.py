from r8d_exact import *
for s in range(19,41):
 I,u,v=data[s];I=tuple(I)
 z,m,a=moments(I)
 h=a.diff()*z-a*z.diff(); d=m.diff()*z-m*z.diff()
 y=Q(u,v)
 bad=[]
 for j,i in enumerate(I):
    Z,M,A=moments(tuple(k for k in I if k!=i))
    if ((A*z-a*Z)*d-(M*z-m*Z)*h).eval(y)*(-1)**(s-2-j)<0:bad.append(i)
 print(s,bad,float(m.eval(y)/z.eval(y)),flush=True)
