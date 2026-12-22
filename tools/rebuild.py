"""Strict clean-room build with no project binary inputs. Run from any directory."""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
import tomllib

BASE = Path(__file__).resolve().parents[1]
ROOT = BASE / "lean"
BRIDGE = BASE / "bridge"
STRICT = ["-DautoImplicit=false", "-DwarningAsError=true"]
CHECKS = ["Audit", "CheckPlanar", "CheckAnswer", "CheckCombined", "Examples"]
CORE = {"Mathlib", "Lean", "Init", "Std"}
EXPECTED = {"Audit": (275, 3789), "CheckPlanar": (472, 9323)}
ARGS = argparse.ArgumentParser(description=__doc__)
ARGS.add_argument("--packages", type=Path, default=ROOT / ".lake" / "packages")
ARGS.add_argument("--out", type=Path, help="new directory, must not already exist")
ARGS.add_argument("-j", "--jobs", type=int, default=2)
ARGS.add_argument("--threads", type=int, default=2)
ARGS.add_argument("--replay", choices=["all", "fresh", "none"], default="fresh",
                  help="all adds module-by-module replay before fresh replay")

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def require(condition, message):
    if not condition:
        raise SystemExit(message)

def sources():
    paths = {}
    for base in (ROOT, BRIDGE, ROOT/"check"):
        for folder in ([ROOT, ROOT/"FPW", ROOT/"Exterior", ROOT/"Rotating"] if base == ROOT else [base]):
            for p in sorted(folder.glob("*.lean")):
                name = ".".join(p.relative_to(base).with_suffix("").parts)
                require(name not in paths, f"Duplicate module {name}")
                paths[name] = p
    paths["Examples"] = BASE / "tests/Examples.lean"
    return paths

def dependencies(paths):
    graph = {}
    for name, path in paths.items():
        if name in CHECKS:
            continue
        raw = path.read_text(encoding="utf-8-sig")
        names = re.findall(r"(?m)^(?:public )?import\s+([\w.]+)", raw)
        graph[name] = {m for m in names if m.split(".")[0] not in CORE}
        require(graph[name] <= paths.keys(), f"{name}: unknown import {graph[name] - paths.keys()}")
    require(len(graph) == 476, f"Unexpected module count {len(graph)}")
    return graph

def run():
    args = ARGS.parse_args()
    require(args.jobs >= 1 and args.threads >= 1, "Use positive parallelism")
    config = ROOT/"lakefile.toml"
    manifest = ROOT/"lake-manifest.json"
    lock = ROOT/"lean-toolchain"
    provenance = ROOT/"planar-sources.json"
    tomllib.loads(config.read_text(encoding="utf8"))
    original = json.loads(provenance.read_text(encoding="utf8"))["files"]
    require(len(original) == 154, "Wrong number of planar sources")
    for f, h in original.items():
        require(digest(ROOT/f) == h, f"Planar source changed: {f}")
    paths = sources()
    graph = dependencies(paths)
    seen = set()
    def visit(name):
        if name in seen:
            return
        seen.add(name)
        for other in graph[name]:
            visit(other)
    visit("Review")
    require(seen == graph.keys(), f"Review does not reach {graph.keys() - seen}")
    require(not graph["Neutral"], "The neutral statement imports project definitions")
    tracked = list(paths.values()) + [manifest, lock, provenance, config]
    def hashes():
        return {p.relative_to(BASE).as_posix(): digest(p) for p in tracked}
    before = hashes()
    deps = []
    for pkg in json.loads(manifest.read_text(encoding="utf8"))["packages"]:
        dep = args.packages.resolve() / pkg["name"]
        require((dep/".git").exists(), f"Missing checkout {dep}")
        sha = subprocess.check_output(["git", "-C", dep, "rev-parse", "HEAD"], text=True).strip()
        require(sha == pkg["rev"], f"Revision mismatch in {dep}")
        deps.append(dep / ".lake/build/lib/lean")
    lake = ROOT/".lake"
    lake.mkdir(exist_ok=True)
    if args.out:
        out = args.out.resolve()
        out.mkdir(parents=True, exist_ok=False)
    else:
        out = Path(tempfile.mkdtemp(dir=lake, prefix="clean-"))
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = str(args.threads)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *deps]))
    lean = subprocess.check_output(["lean","--version"], cwd=ROOT, env=env, text=True).strip()
    require(lock.read_text().strip().split(":v")[-1] in lean, "Lean version mismatch")
    start = time.monotonic()
    def report(message):
        print(f"{time.monotonic()-start:.1f}s {message}", flush=True)
    report(f"{lean} | {len(graph)} sources | {out}")
    def command(name, tag, cmd):
        log = out / f"{name}-{tag}.log"
        with log.open("wb") as stream:
            result = subprocess.run(cmd, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT)
        answer = log.read_text(encoding="utf8", errors="replace")
        if result.returncode or "sorryAx" in answer or "declaration uses 'sorry'" in answer:
            raise RuntimeError(f"{cmd} failed, see {log}\n{answer[-2000:]}")
        return answer
    def build(name):
        p = paths[name]
        target = out / Path(*name.split(".")).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        cmd = ["lean", *STRICT]
        if p.parent == BRIDGE:
            cmd += ["--root=../bridge"]
        if p.parent == ROOT / "check":
            cmd += ["--root=check"]
        if p.parent == BASE / "tests":
            cmd += ["--root=../tests"]
        if name not in CHECKS:
            cmd += ["-o", target]
        cmd += [os.path.relpath(p,ROOT)]
        log = command(name,"compile",cmd)
        if name in EXPECTED:
            modules, thms = EXPECTED[name]
            require(f"CHECKED modules={modules} theorem_declarations={thms}" in log, f"Audit mismatch: {name}")
            observed = set(re.findall(r"^MODULE ([\w.]+)", log, re.M))
            require(len(observed) == modules, f"Wrong module list: {name}")
            if name == "CheckPlanar":
                require(observed == graph.keys()-{"FPW", "Neutral", "Match", "Review"}, "Incomplete joint audit")
        if name in ["CheckAnswer", "CheckCombined", "AllDimensions", "CheckPlanar"]:
            require("'Rotating.all_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,
                    f"Main axiom list mismatch: {name}")
        if name == "Examples":
            require("'ScatteringTest.rejected' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,
                    "Unexpected example result")
        if name in {"Match", "Review"}:
            for theorem in ("matched", "rejected"):
                require(f"'ScatteringTest.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,
                        f"Independent axiom list mismatch: {name}")
        if name == "Review":
            require("SUPPLEMENT modules=3 theorem_declarations=14" in log, "Missing supplementary audit")
        if name not in CHECKS:
            require(target.is_file(), f"Missing file {target}")
        return name
    def replay(name, fresh=False):
        cmd = ["leanchecker"] + (["--fresh"] if fresh else []) + ["-v", name]
        log = command(name,"fresh" if fresh else "replay",cmd)
        require("replaying "+name in log, f"Missing replay for {name}")
        return name
    def process(dag, worker, label):
        order = graphlib.TopologicalSorter(dag)
        order.prepare()
        finished = 0
        with cf.ThreadPoolExecutor(max_workers=args.jobs) as executor:
            pending, ready = set(), []
            while order.is_active():
                ready.extend(order.get_ready())
                while len(pending) < args.jobs and ready:
                    pending.add(executor.submit(worker, ready.pop()))
                done, pending = cf.wait(pending, return_when=cf.FIRST_COMPLETED)
                for future in done:
                    name = future.result()
                    order.done(name)
                    finished += 1
                    report(f"{label} {finished}/{len(dag)} {name}")
    process(graph, build, "compiled")
    process({n: set() for n in CHECKS}, build, "audited")
    if args.replay == "all":
        # Each root includes its descendants in leanchecker ordinary mode.
        roots = {n.split(".")[0] for n in graph}
        process({n: set() for n in sorted(roots)}, replay, "replayed")
        observed = set()
        for name in roots:
            log = (out / f"{name}-replay.log").read_text(encoding="utf8")
            observed.update(re.findall(r"^replaying ([\w.]+)", log, re.M))
        require(observed == graph.keys(), f"Replay coverage mismatch: {observed ^ graph.keys()}")
    if args.replay != "none":
        for name in ["AllDimensions", "Review"]:
            replay(name, fresh=True)
            report(f"fresh replay {name}")
    require(before == hashes(), "A source changed during the build")
    (out/"result.json").write_text(json.dumps(dict(lean=lean,sources=before,replay=args.replay,
        modules=len(graph),audits=EXPECTED), indent=2)+"\n", encoding="utf8")
    report("PASS")

if __name__ == "__main__":
    run()
