"""Read the pinned constantterm/gln Git tree without running any of its code.

python -X utf8 -IB roadmap/gln_coverage.py --repo ../gln-source
"""
from argparse import ArgumentParser
from collections import Counter
import hashlib
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryFile

PIN = "9924a353b78b2920c20fdf585ae0e302d6206451"
A = "AnabelianGeometry/CoveringTowers/Exponent/"
D = "ArtinConjecture/AllFields/EisensteinDivisor/Ladder/"
G = "GaussianModel/Arakelov/FlagBundles/"
WANT = {
    "Results/All": ["import Results.Main"],
    "Results/Main": ["theorem hasse_weil_smooth_proper", "theorem purity_and_riemann_hypothesis"],
    "Challenge": ["def Family.IsAlgebraic", "def Motive.Hom", "def HomologicalMotiveRealisations",
                  "def TateTwistSubquotients"],
    A+"Adams": ["theorem map_powerMap_sub_mem", "theorem eq_augmentation_of_map_powerMap"],
    A+"Main": ["theorem eq_one_of_isAdamsImage"],
    D+"CyclicWords/CyclicCutIndependence": ["theorem cut ", "theorem tuples "],
    D+"CyclicWords/FrameRelations": ["theorem form_eq ", "theorem relationElement_frame"],
    D+"CyclicWords/SymbolTracePairing": ["theorem of_trace "],
    D+"Shirshov": ["theorem trace_mem_closure"],
    G+"AdamsOperation": ["theorem IsLine.adams"],
    G+"DiagonalWeight": ["theorem lead_adams"],
    "GaussianModel/Ramanujan/Cycles/DimensionFiltration": ["theorem one_sub_twist_pow"],
    "ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/HighDegreeVanishing/Main":
        ["theorem high_null_of"],
    "AnabelianGeometry/Foundations/Curves/ChowRigidity/Vanishing":
        ["theorem regularLiftDerivationValue_of_constantLiftValue"],
}
IMPORT = re.compile(rb"^(?:(?:public|private|meta|protected)\s+)?import\s+([^\s/]+)",re.M)
KEYS = ["beilinson", "soulé", "soule", "higher chow", "higherchow", "motiviccohom",
        "motivic cohom", "milnork", "quillenk", "algebraicktheory", "k-theory", "sorry"]
if not __debug__:
    raise RuntimeError("Enable assertions")


def check(repo):
    git = ["git", "-C", str(repo)]
    rows = sp.check_output(git+["ls-tree","-lrz",PIN]).split(b"\0")
    files = []
    for row in rows:
        if not row:
            continue
        meta,src = row.split(b"\t",1)
        mode,kind,key,length = meta.split()
        if kind==b"blob" and src.endswith(b".lean"):
            files.append((src[:-5].decode(),key,int(length)))
    counts, graph, found = Counter(), {}, set()
    dig = hashlib.sha256()
    print("tree",PIN,"Lean files",len(files),"bytes",sum(n for _,_,n in files),flush=True)
    total=0
    with TemporaryFile() as batch:
        batch.writelines(key+b"\n" for _,key,_ in files)
        batch.seek(0)
        with sp.Popen(git+["cat-file","--batch"],stdin=batch,stdout=sp.PIPE,bufsize=2**20) as pr:
            for p,k,n in files:
                assert pr.stdout.readline().strip().split()==[k,b"blob",str(n).encode()]
                s=pr.stdout.read(n)
                assert len(s)==n and pr.stdout.read(1)==b'\n'
                dig.update(k+b"\t"+p.encode()+b"\n")
                total+=s.count(b'\n')
                graph[p.replace("/",".")]=[t.decode() for t in IMPORT.findall(s)]
                if p in WANT:
                    found.add(p)
                    print(p,k.decode()[:12],",".join(str(s[:s.index(t.encode())].count(b"\n")+1)
                                                        for t in WANT[p]),flush=True)
                low=s.lower()
                for t in KEYS:
                    if t.encode() in low:
                        counts[t]+=1
                        if t=="sorry":
                            assert p=="Challenge"
                            print("literal sorry tokens",len(re.findall(rb"\bsorry\b",s)))
                        if t=="motivic cohom":
                            assert low.count(b"motivic cohom")==1
                            assert b"open AbelianModularity (IsTate motivic cohomology)" in s
            assert pr.wait()==0
    assert found==set(WANT)
    print("line feeds",total,"ordered paths and Git blob ids",dig.hexdigest())
    print("files with literal:",{k:counts[k] for k in KEYS})
    for start in ["Results.Main","Results.All"]:
        seen={start}
        todo=[start]
        while todo:
            for dep in graph[todo.pop()]:
                if dep in graph and dep not in seen:
                    todo.append(dep)
                    seen.add(dep)
        print("static local imports",start,len(seen),"challenge", "Challenge" in seen)
        if start=="Results.All":
            assert graph.keys()-seen=={"Challenge"}
    print("Static source checks only. No gln declaration was executed.")


if __name__=="__main__":
    a=ArgumentParser(description=__doc__)
    a.add_argument("--repo",type=Path,required=True)
    check(a.parse_args().repo)
