"""Compare every original slot and word with a clean copy of the input replay."""
from pathlib import Path
import sys
import check56 as c
if not __debug__:raise RuntimeError('Assertions required')
if __name__=="__main__":
    original=Path(sys.argv[1]).resolve()
    for f in ['pentads.csv','solution.json']:
        assert Path(f).read_bytes()==(original/f).read_bytes(),f
    sys.path.insert(0,str(original))
    from files import read
    from stress import adversarial
    from relators import recover
    C=read(original/'pentads.csv')
    G,F=adversarial(C)
    R,T,arcs,pieces=recover(G,F)
    s,g,f,z,r,t=c.read_stress()
    assert [c.red(*a) for a in G]==g
    assert C==z and F==f
    assert list(map(list,R))==r and T==t
    print('matched',len(C),'pentads',len(G),'slots',len(R),'words and coefficients')
    print(arcs,'arcs',pieces,'ordered circuits')
