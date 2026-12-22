"""Check the common-component strengthening against an existing project build."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

BASE = Path(__file__).resolve().parents[1]
LEAN = BASE / "lean"
EVIDENCE = LEAN / "evidence"
NAMES = ["CommonStatement","Shared","Labelled","CheckShared"]
TERMS = ["Rotating.all_dimensions","ScatteringTest.matched","ScatteringTest.rejected",
         "Rotating.fixed_count","ScatteringTest.with_shared_components"]
AXIOMS = " depends on axioms: [propext, Classical.choice, Quot.sound]"

def require(condition,message):
    if not condition:
        raise SystemExit(message)

def read(path):
    return json.loads(path.read_text(encoding="utf8"))

def hashes():
    recorded = {**read(EVIDENCE/"source-sha256.json"), **read(EVIDENCE/"shared-sha256.json")}
    require(len(recorded)==489 and all(f"supplement/{m}.lean" in recorded for m in NAMES),
            "Incomplete source inventory")
    for name,digest in recorded.items():
        data = (BASE/name).read_bytes().replace(b"\r\n",b"\n")
        require(hashlib.sha256(data).hexdigest()==digest, f"Source mismatch in {name}")
    return recorded

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--compiled",type=Path,default=LEAN/".lake/build/lib/lean",
                    help="Directory containing the previously compiled 476 project modules")
    ap.add_argument("--packages",type=Path,default=LEAN/".lake/packages")
    ap.add_argument("--threads",type=int,default=2)
    ap.add_argument("--out",type=Path,help="New output directory")
    args = ap.parse_args()
    require(args.threads>0,"Threads must be positive")
    before=hashes()
    pre=args.compiled.resolve()
    modules={p.relative_to(pre).with_suffix("").as_posix().replace("/",".")
             for p in pre.rglob("*.olean")}
    audited=set(re.findall(r"^MODULE ([\w.]+)$",
                (EVIDENCE/"CheckPlanar.log").read_text(encoding="utf8"),re.M))
    require(len(audited)==472 and modules==audited|{"Neutral","FPW","Match","Review"},
            "Rebuild the 476 base modules in a clean directory")
    for name in ("CommonStatement","Shared","Labelled","CheckShared"):
        require(not (pre/f"{name}.olean").exists(), "Stale supplement in base directory")
    deps=[]
    for pkg in read(LEAN/"lake-manifest.json")["packages"]:
        dep=args.packages.resolve()/pkg["name"]
        sha=subprocess.check_output(["git","-C",dep,"rev-parse","HEAD"],text=True).strip()
        require(sha==pkg["rev"],"Wrong dependency "+pkg["name"])
        deps.append(dep/".lake/build/lib/lean")
    (LEAN/".lake").mkdir(exist_ok=True)
    if args.out:
        out=args.out.resolve()
        out.mkdir(parents=True,exist_ok=False)
    else:
        out=Path(tempfile.mkdtemp(dir=LEAN/".lake",prefix="labels-"))
    env=os.environ.copy()
    env["LEAN_PATH"]=os.pathsep.join(map(str,[out,pre,*deps]))
    env["LEAN_NUM_THREADS"]=str(args.threads)
    env["LEAN_ABORT_ON_PANIC"]="1"
    version=subprocess.check_output(["lean","--version"],cwd=LEAN,env=env,text=True).strip()
    require((LEAN/"lean-toolchain").read_text().strip().split(":v")[-1] in version,
            "Wrong Lean toolchain")
    print(version,"\nChecking the supplement in",out,flush=True)
    def invoke(log,cmd):
        target=out/f"{log}.log"
        with target.open("wb") as stream:
            result=subprocess.run(cmd,cwd=LEAN,env=env,stdout=stream,stderr=subprocess.STDOUT)
        text=target.read_text(encoding="utf8")
        require(result.returncode==0 and "sorryAx" not in text and "error:" not in text,
                f"Failed {log} at {target}\n{text[-1500:]}")
        print(log,"passed",flush=True)
        return text
    for name in NAMES:
        binary=out/f"{name}.olean"
        log=invoke(name,["lean","-DautoImplicit=false","-DwarningAsError=true","--root=../supplement",
                         "-o",binary,f"../supplement/{name}.lean"])
        require(binary.is_file(),"Missing output for "+name)
        if name=="CheckShared":
            require("SHARED modules=3 theorem_declarations=27" in log,"Audit count mismatch")
            require(set(re.findall(r"^MODULE ([\w.]+)$",log,re.M))==set(NAMES[:-1]),"Audit coverage")
            for term in TERMS:
                require(f"'{term}'"+AXIOMS in log,"Axiom test failed for "+term)
    for name in NAMES:
        log=invoke(name+"-kernel",["leanchecker","-v",name])
        require(f"replaying {name}" in log.splitlines(),"Missing replay for "+name)
    log=invoke("CheckShared-fresh",["leanchecker","--fresh","-v","CheckShared"])
    require("replaying CheckShared with --fresh" in log.splitlines(),"Missing fresh replay")
    require(before==hashes(),"Inputs changed during the run")
    result=dict(lean=version,sources=before,base=len(modules),extra=NAMES,
                terms=TERMS,fresh="CheckShared",audited=[3,27])
    (out/"result.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print("SHARED_VERIFICATION_PASS")

if __name__=="__main__":
    main()
