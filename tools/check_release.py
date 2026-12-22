"""Verify the source distribution without importing Lean or downloading packages.

Run tools/rebuild.py to check proof terms. This script checks files and inventories.
"""
from __future__ import annotations

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT/"lean/evidence"
EXPECTED = {"Audit":(275,3789), "CheckPlanar":(472,9323), "Review":(3,14), "CheckShared":(3,27)}

def require(ok, msg):
    if not ok:
        raise SystemExit(msg)

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def load(path):
    return json.loads(path.read_text(encoding="utf-8"))

def relative_file(name):
    path = (ROOT / name).resolve()
    require(path.is_relative_to(ROOT) and path.is_file(), f"Missing or out-of-tree file {name}")
    require(path.relative_to(ROOT).as_posix()==name, f"Non-canonical relative path {name}")
    return path

def check_sums():
    sums=ROOT/"SHA256SUMS"
    listed=set()
    for line in sums.read_text(encoding="utf8").splitlines():
        m=re.fullmatch(r"([0-9a-f]{64})  ([^\r\n]+)",line)
        require(m is not None, "Malformed checksum line")
        expected, name = m.groups()
        require(name not in listed and name!="SHA256SUMS", f"Bad entry {name}")
        require(digest(relative_file(name))==expected, f"Checksum mismatch in {name}")
        listed.add(name)
    require({"README.md","README.zh.md","lean/evidence/source-sha256.json",
             "lean/verify.ps1","tools/rebuild.py","tools/check_shared.py","lean/evidence/shared-sha256.json","docs/volume.en.pdf","docs/volume.zh.pdf",
             "docs/lab.html","catalog/search.html","catalog/declarations.json"}<=listed,"Incomplete manifest")
    print("Verified checksums",len(listed))
    return listed

def check_sources(listed):
    hashes=load(EVIDENCE/"source-sha256.json")
    planar=load(ROOT/"lean/planar-sources.json")
    require(len(hashes)==485 and len(planar["files"])==154,"Source inventory size")
    require(len([k for k in hashes if k.endswith(".lean")])==481,"Wrong Lean file count")
    extra=load(EVIDENCE/"shared-sha256.json")
    require(set(extra)=={f"supplement/{m}.lean" for m in
        ["CommonStatement","Shared","Labelled","CheckShared"]},"Strengthening inventory")
    hashes.update(extra)
    for name,h in hashes.items():
        require(name in listed, "Omitted source "+name)
        require(digest(relative_file(name))==h,"Source mismatch "+name)
    for name,h in planar["files"].items():
        require(hashes.get("lean/"+name)==h,"Planar inventory mismatch "+name)
    require({k for k in listed if k.endswith(".lean")}-{k for k in hashes if k.endswith(".lean")}
            =={"tools/DeclIndex.lean"},"Unknown Lean file")
    for name in ("lean/CheckAnswer.lean", "bridge/CheckCombined.lean"):
        lines=(ROOT/name).read_text(encoding="utf8").splitlines()
        require("example : Rotating.answer := Rotating.all_dimensions" in lines,"Original test changed "+name)
    neutral=(ROOT/"lean/check/Neutral.lean").read_text(encoding="utf8")
    imports=re.findall(r"(?m)^import ([\w.]+)",neutral)
    require(imports and all(m.startswith("Mathlib.") for m in imports),"Unexpected Neutral imports")
    label=(ROOT/"supplement/CommonStatement.lean").read_text(encoding="utf8")
    require(re.findall(r"(?m)^import ([\w.]+)",label)==["Neutral"],"Unexpected shared statement import")
    print("Verified source inventories",len(hashes),"files including",len(planar["files"]),"planar modules")

def check_records(listed):
    for name,(m,n) in EXPECTED.items():
        log=(EVIDENCE/f"{name}.log").read_text(encoding="utf8")
        require(f"modules={m} theorem_declarations={n}" in log,"Counts mismatch "+name)
        require("sorryAx" not in log and "error:" not in log,"Broken record "+name)
        if name!="Review":
            require(len(set(re.findall(r"(?m)^MODULE ([\w.]+)$",log)))==m, "Module count "+name)
    terms={"AllDimensions":["Rotating.all_dimensions","Rotating.refute_unique"],
           "Match":["ScatteringTest.matched","ScatteringTest.rejected"],
           "CheckShared":["Rotating.fixed_count","ScatteringTest.with_shared_components"]}
    expected=" depends on axioms: [propext, Classical.choice, Quot.sound]"
    for root,items in terms.items():
        log=(EVIDENCE/f"{root}.log").read_text(encoding="utf8")
        for item in items:
            require(f"'{item}'"+expected in log,"Axiom inventory mismatch "+item)
    for root in ["CommonStatement","Shared","Labelled"]:
        log=(EVIDENCE/f"{root}-kernel.log").read_text(encoding="utf8")
        require(log.strip()=="replaying "+root,"Missing ordinary replay "+root)
    for root in ["AllDimensions","Match","Review","CheckShared"]:
        for name,extra in [("kernel",""),("fresh"," with --fresh")]:
            log=(EVIDENCE/f"{root}-{name}.log").read_text(encoding="utf8")
            require(f"replaying {root}{extra}" in log,"Missing replay transcript "+root)
    base={s for s in listed if s.endswith(".lean") and not s.startswith(("tools/","supplement/"))}
    require(len(base)==481, "Incorrect base source count")
    status=load(EVIDENCE/"reproduction.json")
    require(status["baseInventorySHA256"]==digest(EVIDENCE/"source-sha256.json") and
            status["additionalInventorySHA256"]==digest(EVIDENCE/"shared-sha256.json"),"Hash inventory mismatch")
    require([r["outcome"] for r in status["checks"]]==[
        "ROTATING_VERIFICATION_PASS","PASS","PASS","SHARED_VERIFICATION_PASS"],"Check summary mismatch")
    replay=(EVIDENCE/"replay.log").read_text(encoding="utf8").splitlines()
    audited=set(re.findall(r"(?m)^MODULE ([\w.]+)$",(EVIDENCE/"CheckPlanar.log").read_text(encoding="utf8")))
    require(replay==["replaying "+m for m in sorted(audited|{"FPW","Neutral","Match","Review"})],
            "Ordinary replay list mismatch")
    db=load(ROOT/"catalog/declarations.json")
    require(len(db["rows"])==11790 and sum(r["theorem"] for r in db["rows"])==9337,
            "Declaration inventory mismatch")
    require(len(db["modules"])==475 and len(db["routes"])==28,"Module or path count")
    for target,route in db["routes"].items():
        nodes=[db["rows"][i] for i in route]
        require(nodes[0]["name"]=="Rotating.all_dimensions" and nodes[-1]["name"]==target,
                "Broken path to "+target)
        require(all(b["id"] in a["uses"] for a,b in zip(nodes,nodes[1:])), "Invalid reference "+target)
    counts=Counter(r["module"] for r in db["rows"])
    for name,part in db["modules"].items():
        require(part["all"]==counts[name],"Module count mismatch "+name)
        relative_file(part["path"])
    print("Verified audit summaries, axiom logs, replay transcripts and catalogue paths")

def main():
    if len(sys.argv)>1:
        raise SystemExit("Usage: python tools/check_release.py")
    files=check_sums()
    check_sources(files)
    check_records(files)
    print("FILE_CHECK_PASS")

if __name__=="__main__":
    main()
