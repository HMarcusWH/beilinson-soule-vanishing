from solve import solve,read
C=read('pentads.csv')
for i in [1,2,3]:
    print('offset',i,flush=True)
    data=solve(C,offset=i)
