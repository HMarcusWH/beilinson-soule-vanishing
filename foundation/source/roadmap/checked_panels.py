"""Signed lifts and filtered comparisons using Encabulator-2 f90f802c.

Use python -X utf8 -IB roadmap/checked_panels.py --help for the interface.
With --replay, all questions are regenerated, including signs, in the
absence of the native executable. Lean is needed for review of compositions.
"""
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as Q
import json
import os
from pathlib import Path
import runpy
import sys
from unittest.mock import patch

if not __debug__:
    raise RuntimeError("Enable assertions")

here = Path(__file__).resolve().parent


def deliver(key, data):
    raw = json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()
    file = folder / (key+".json")
    if replay:
        assert file.read_bytes() == raw
    else:
        file.write_bytes(raw)


def query(key, op, data, path, formal=False, objectives=None):
    plan = shtuka("plan", op, data)["plan"]
    if replay:
        obj = json.loads((folder/(key+".json")).read_bytes())
        assert obj["operation"] == op and obj["data"] == data
        evidence = obj["evidence"]
    else:
        response = shtuka("compose" if formal else "solve", op, data)
        assert response["verified"]
        evidence = response["evidence"]
    with patch.dict(os.environ):
        os.environ.pop("ENCABULATOR_NATIVE", None)
        check = shtuka("review" if formal else "check", op, data, evidence)
        assert check["verified"] and check["evidence"] == evidence
        if formal:
            c = check["conclusion"]
            assert c["scope"] == "joint_checked_premises" and c["premises_met"]
            print(key, "premises", sorted(c["premises"]), "schedules", len(c["schedules"]),
                  "outstanding", c["outstanding"], flush=True)
        ev = evidence["finite"] if formal else evidence
        assert ev["input_sha256"] == plan["input_sha256"]
        result = ev["result"]
        # Change an answer while retaining all input identifiers.
        bad = deepcopy(ev)
        p = bad["result"]
        for k in path[:-1]:
            p = p[k]
        i = path[-1]
        assert type(p[i]) is int
        p[i] += 1
        try:
            shtuka("check", op, data, bad)
        except ToolFailure as e:
            assert e.code == Code.REJECTED
        else:
            raise AssertionError((key, "accepted an altered answer"))
        obj = dict(operation=op, data=data, evidence=evidence)
        if objectives:
            evl = shtuka("evaluate", op, data, evidence, objectives)
            assert evl["verified"]
            obj.update(objectives=objectives, assessment=evl["assessment"])
    deliver(key, obj)
    print("verified", key, "and rejected altered", ".".join(map(str, path)), flush=True)
    return result, obj.get("assessment")


def web():
    block = runpy.run_path(str(here/"web_obstruction.py"))["block"]
    for center, order in [(0, 3), (0, 4), (-2, 4)]:
        data = dict(nodes=[0, 2, -4, -2, -1], center=center, through=order)
        r, _ = query(f"moment-{center}-{order}", "moment_observations", data, ["ranks", -1])
        assert r["ranks"] == list(range(1, order+2))
        assert r["map"]["columns"] == [[str((x-center)**j) for x in data["nodes"]]
                                      for j in range(order+1)]
    for n in (0, 1, 2, 36):
        q = dict(source=block(n, 3), block=0)
        r, _ = query(f"integral-{n}", "integral_pages", q, ["summary", "h1", "free_rank"], n==36)
        h = r["summary"]
        assert h["h1"] == dict(free_rank=int(n==0), torsion=[str(n)] if n>1 else [])
        assert h["integral_member"] == (n==1)
        assert h["scope"] == "selected_integral_block" and h["assembly_convergence"] is None
        if n>1:
            assert any(t["certificate"]["conclusion"]["section_status"] == "nonsplit"
                       for t in r["h1_transitions"])
        for page in [2, 3, 4]:
            r, _ = query(f"transport-{n}-{page}", "transport_page", dict(q, page=page),
                         ["summary", "stable_dimension"], n==36 and page==3)
            assert r["summary"]["stable_dimension"] == 2*int(n==0)
            for name in ("inclusion", "projection"):
                z = r[name]["evidence"]["result"]["conclusion"]
                assert z["page"] == page and z["d_rank"] == int(page==3 and n!=0)
                assert z["map_rank"] == z["dimension"] == 2*int(n==0 or page<=3)
                assert z["next_dimension"] == 2*int(n==0 or page<3)
        s = block(n, 0)
        s["index"] = dict(assembly="direct_sum", linear=[[1,1],[1,1]], absolute=[[1,0],[1,1]])
        blocks = [1,3,-3,3,5]
        data = dict(source=s, blocks=blocks, step=0, start=0, limit=5, partial=False)
        goals = [dict(stable_by=4), dict(integral_member=True), dict(formal_schedule=True)]
        r, assessment = query(f"window-{n}", "block_window", data, ["covered"], n==36, goals)
        assert r["covered"] == 5 and r["complete"]
        assert [x["witness"] for x in r["rows"]] == [0,1,2,1,3]
        a, b, c = assessment["answers"]
        assert a["complete"] and b["complete"] and c["complete"] == (n==36)
        for j, v in enumerate(blocks):
            f = a["decisions"][j]["facts"]
            assert f["stable_by"] == (abs(v)+1 if n else 1)
            assert f["survivors_at_least"] == 2*int(n==0)
            assert (b["decisions"][j]["status"] == "pass") == (n==1)
        assert c["pareto"] == (list(range(5)) if n==36 else [])


def pencils():
    P = runpy.run_path(str(here/"pencil_network.py"))
    raw, rec = P["network"]()
    deliver("graph",rec)
    A = P["A"]
    b = A["condense"](A["reduce_pivots"](raw,False))
    eq = b["eq"]
    masks = [int(j[1:]) for j in b["names"]]
    assert masks==[7,11,13,14,19,21,22,25,26,28,31]
    # The 50 distinct rows are precisely all edges in this network.
    origin, top = 0,31
    def gradient(u,v):
        return tuple([int(u==t)-int(v==t) for t in masks]+[int(v==0)-int(u==0)])
    for a in masks[:10]:
        assert gradient(a,origin) in eq and gradient(a,top) in eq
        for c in masks[:10]:
            if a<c:
                assert (gradient(a,c) in eq)==((a^c).bit_count()==2)
    assert len(eq)==50
    # Each selected path of length 3 is a true linear combination of raw rows.
    # Measure 4 disjoint pairs, with one missing row or path allowed.
    W = rec["paths"][:4]
    target = ["0"]*10+["1"]
    keys = [(p["vertices"][3],other) for p in W for other in (0,31)]
    assert len(set(keys))==8
    for p in W:
        t = p["vertices"][3]
        assert p["vertices"][0]==31 and p["vertices"][-1]==0
        for i,j,flip in [(3,6,1),(0,3,-1)]:
            v = p["path"][i:j]
            vec = [sum(s*flip*raw[2][k].get(raw[4][r],0) for r,s in v)
                   for k in rec["columns"][1:]]
            rhs = sum(s*flip*raw[3].get(raw[4][r],0) for r,s in v)
            assert all(c==0 for c in vec[:75])
            assert tuple(vec[75:]+[rhs])==gradient(t,0 if i==3 else 31)
    def ask(tag,pairs,loss,bound,cost=None):
        rows = [gradient(u,v) for u,v in pairs]
        assert all(g in eq for g in rows)
        q = dict(measurements=[list(map(str,g[:-1])) for g in rows],
                 costs=cost or [1]*len(rows), target=target, loss=loss, radius="1",
                 max_error_squared=str(bound))
        r,_ = query(tag,"recovery_design",q,["minimum_cost"])
        assert r["scope"]=="all_subsets_declared_loss"
        return r
    for loss in (0,1):
        for k in range(1+loss,5):
            r = ask(f"recover-{loss}-{k}",keys,loss,Q(2,k-loss))
            assert r["minimum_cost"]==2*k
            assert set(r["winners"])=={m for m in range(256)
                                       if m.bit_count()==2*k
                                       and all(((m>>(2*j))&3) in [0,3] for j in range(4))}
            for i,z in enumerate(r["panels"]):
                pairs = sum(((i>>(2*j))&3)==3 for j in range(4))
                if not pairs:
                    assert "separator" in z
                else:
                    assert Q(z["gain_squared"])==Q(2,pairs)
    # A connector can improve the optimum with five rows.
    a,c = sorted([keys[0][0],keys[2][0]])
    r = ask("connector",keys[:4]+[(a,c)],1,"5/3")
    assert r["minimum_cost"]==5 and r["winners"]==[31]
    assert r["feasible"]==[[31,5,"5/3"]]
    # Reconstruct a signed shortest certificate in uncontracted coordinates.
    p = W[0]
    rows = []
    for i,sign in p["path"]:
        v,w,s = rec["edges"][i]
        rows.append([str(s*(int(v==t)-int(w==t))) for t in p["vertices"][:-1]])
    q = dict(measurements=rows,costs=[1]*6,target=["1"]+["0"]*5,loss=0,
             radius="1",max_error_squared="6")
    r,_ = query("signed-path","recovery_design",q,["minimum_cost"])
    assert r["winners"]==[63] and r["panels"][-1]["decoder"]==[str(s) for i,s in p["path"]]
    print("checked all",7*256+32+64,"subset panels",flush=True)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("case", choices=["web", "pencils"])
    p.add_argument("--engine", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--lean", type=Path)
    p.add_argument("--native", type=Path)
    p.add_argument("--replay", action="store_true")
    args = p.parse_args()
    folder, replay = args.out, args.replay
    sys.path.insert(0, str(args.engine.resolve()/"companions/mcp/src"))
    from encabulator_mcp.shtuka import shtuka, producer_identity
    from encabulator_mcp.failures import ToolFailure, Code
    if args.lean:
        os.environ["ENCABULATOR_LEAN"] = str(args.lean.resolve(strict=True))
    if replay:
        os.environ.pop("ENCABULATOR_NATIVE", None)
        assert folder.is_dir()
    else:
        if args.native:
            os.environ["ENCABULATOR_NATIVE"] = str(args.native.resolve(strict=True))
        assert producer_identity()["compatible"]
        folder.mkdir()
    if args.case == "web":
        web()
    else:
        pencils()
    print("complete", args.case, "replay" if replay else "production")
