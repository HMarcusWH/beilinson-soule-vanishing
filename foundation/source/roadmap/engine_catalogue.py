"""Run, replay and try to falsify each of the 50 upstream examples.
Requires Encabulator-2 f90f802c, with its native and Lean executables.
"""
from argparse import ArgumentParser
from pathlib import Path
import os,sys
from copy import deepcopy
from unittest.mock import patch
import traceback

if not __debug__:
    raise RuntimeError("Enable assertions")

p=ArgumentParser(description=__doc__)
p.add_argument("--engine",type=Path,required=True)
p.add_argument("--native",type=Path,required=True)
p.add_argument("--lean",type=Path,required=True)
args=p.parse_args()
sys.path.insert(0,str(args.engine.resolve()/"companions/mcp/src"))
os.environ["ENCABULATOR_NATIVE"]=str(args.native.resolve(strict=True))
os.environ["ENCABULATOR_LEAN"]=str(args.lean.resolve(strict=True))
from encabulator_mcp.shtuka import shtuka,producer_identity
from encabulator_mcp.failures import ToolFailure,Code
from encabulator_mcp.shtuka_pipeline import _pairs
print(producer_identity())
assert producer_identity()["compatible"]
catalog=shtuka('catalogue')['operations']
passed=neg=joined=failed=0
tasks=[]
for op,e in sorted(catalog.items()):
    q=e["example"]["data"]
    try:
        p=shtuka("plan",op,q)["plan"]
        sol=shtuka('solve',op,q)
        ev=sol["evidence"]
        assert p["input_sha256"]==ev["input_sha256"] and sol["verified"]
        with patch.dict(os.environ):
            os.environ.pop("ENCABULATOR_NATIVE")
            assert shtuka("check",op,q,ev)==sol
            for key,alt in [("input_sha256","0"*64),("result",{})]:
                x=deepcopy(ev);x[key]=alt
                try:shtuka("check",op,q,x)
                except ToolFailure as e:assert e.code==Code.REJECTED
                else:raise AssertionError((op,key))
                neg+=1
        passed+=1
        formal=bool(sol["handoffs"] or _pairs(op,ev["result"]))
        if formal: tasks.append((op,q,ev))
        print("PASS",op,sol["delivery"]["evidence_bytes"],p["route"],formal)
    except Exception:
        traceback.print_exc()
        failed+=1
print("DIRECT",passed,neg,len(tasks),failed)
for op,q,ev in tasks:
    try:
        comp=shtuka("compose",op,q)
        assert comp["verified"] and comp["evidence"]["finite"]==ev
        with patch.dict(os.environ):
            os.environ.pop("ENCABULATOR_NATIVE")
            assert shtuka("review",op,q,comp["evidence"])==comp
        c=comp["conclusion"]
        print("REVIEW",op,len(c["schedules"]),len(c["premises"]),c["premises_met"],c["outstanding"])
        joined+=1
    except Exception:
        print("ERROR",op)
        traceback.print_exc()
        failed+=1
print("TOTAL",passed,neg,joined,failed)
assert passed==50 and neg==100 and joined==len(tasks) and not failed
