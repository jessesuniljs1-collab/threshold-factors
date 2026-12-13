from r9b_cert import run
import sys
for arg in sys.argv[1:]:
    k,*o=map(int,arg.split(','))
    base=2*k+k%2
    x,bad,y=run(k,[base+i for i in o],False)
    print(k,o,[j-base for j in bad],x,flush=True)
