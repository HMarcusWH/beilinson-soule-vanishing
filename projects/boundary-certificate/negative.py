"""Deliberately damage a signed coefficient, one input endpoint and one crossing block."""
from pathlib import Path
import tempfile,sys
sys.path.insert(0,str(Path(__file__).parent.resolve()))
import verify as v
import repair
if not __debug__:raise SystemExit("Run without -O.")
def test():
    # The first block has centered slots. Truncating to one incomplete
    # subfamily would also fail, so explicitly test the complete high family.
    archive=v.raw(v.HOME/'raw.dat.gz')
    def changed():
        first=True
        for tag,b,n,rows in archive:
            if first:
                a,w=rows[0];rows[0]=a,-w;first=False
            if tag!='high':
                yield 'stop',b,n,rows
                raise RuntimeError("perturbed family was accepted")
            yield tag,b,n,rows
    try:v.analyze(changed())
    except AssertionError:print("rejected sign change inside the first family")
    else:raise RuntimeError("false positive")
    with tempfile.TemporaryDirectory() as w:
        p=Path(w)/'bad.csv'
        t=(v.HOME/'paired-endpoints.csv').read_bytes()
        assert b'493/472' in t
        p.write_bytes(t.replace(b'493/472',b'494/472',1))
        try:v.check_csv(p)
        except AssertionError:print("rejected altered original endpoint")
        else:raise RuntimeError("false positive")
    print("verified crossing correction and rejected reversed block",repair.verify_crossing())
if __name__=="__main__":test()