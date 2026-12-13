from r9a_cert import verify
for k in (321,345,365,385,400):
 r=2*k-2+k%2
 for gaps in [[6,0,-2],[6,0,-6,-4],[6,0,-2,-4],[10,0,-2],[6,4,-2],[6,0,-6]]:
    try:verify(k,[r-i for i in gaps],5*k+80,True)
    except AssertionError as e:print(k,gaps,e,flush=True)
    else:
        print(k,gaps,'candidate',flush=True)
        break

