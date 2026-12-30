"""Specialize the independently derived order-four chart and review RE2 proofs."""
import json,os,sys
from copy import deepcopy
from unittest.mock import patch
from encabulator_mcp import shtuka as a
from encabulator_mcp.failures import ToolFailure
if not __debug__:raise RuntimeError('Run without -O')
def make(e,n):
    q=deepcopy(a.describe('integral_pages')['operations']['integral_pages']['example']['data'])
    q['block']=0
    q['source'].update(index=None,weights=[[e,0],[e,e]],differentials=[[['1',str(36-2*n)],['0',str(n)]]])
    assert q['source']['rhs']==['0','1']
    return q
def main():
    rows=[]; op='integral_pages'
    for e in (1,3,5,16):
        for n in (0,-1,1,-2,2,36,72):
            q=make(e,n)
            ans=a.shtuka('solve',op,q)
            ev=ans['evidence']
            with patch.dict(os.environ,ENCABULATOR_NATIVE=''):
                assert a.shtuka('check',op,q,ev)==ans
                bad=deepcopy(ev);bad['result']['summary']['integral_member']=abs(n)!=1
                try:a.shtuka('check',op,q,bad)
                except ToolFailure as err:assert err.code.value=='CERTIFICATE_REJECTED',err.code
                else:raise AssertionError
            res=ev['result'];s=res['summary']
            assert s['integral_member']==(abs(n)==1)
            assert s['h1']==dict(free_rank=int(n==0),torsion=([str(abs(n))] if abs(n)>1 else []))
            assert s['assembly_convergence'] is None and s['finite_colimit_strong']
            pg=res['schur_pages']['pages']['evidence']['result']['conclusion']
            assert pg['stable_dimension']==(0 if n else 2) and pg['stable_from']==(e+1 if n else 1)
            rec=dict(e=e,n=n,data=q,evidence=ev,tamper_rejected=True)
            if (e,n) in ((3,36),(16,36)):
                p=a.shtuka('compose',op,q)
                with patch.dict(os.environ,ENCABULATOR_NATIVE=''):
                    b=a.shtuka('review',op,q,p['evidence'])
                    assert b['verified'] and b['conclusion']==p['conclusion']
                    rec['evaluated']=a.shtuka('evaluate',op,q,p['evidence'],objectives=[
                        {'stable_by':e,'integral_member':True},{'formal_schedule':True,'stable_by':e+1}])
                print('joined',e,n,str(b['conclusion'])[:600],file=sys.stderr)
                rec['composed']=p
                for page in [e,e+1]:
                    d=dict(q,page=page);r=a.shtuka('solve','transport_page',d)
                    assert a.shtuka('check','transport_page',d,r['evidence'])==r
                    rec['transport'+str(page)]=r['evidence']
            rows.append(rec)
    print(json.dumps(rows))
if __name__=='__main__':main()
