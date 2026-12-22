"""Build the offline Lean catalogue from the compiled declarations of Review."""
from collections import Counter, defaultdict, deque
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CAT = ROOT / "catalog"
INV = ROOT / "lean/evidence/source-sha256.json"
MAIN = "Rotating.all_dimensions"
KEYS = [
    ("Rotating.all_dimensions", "无条件主定理", "Main theorem"),
    ("Rotating.refute_unique", "逐参数否定唯一性", "Failure of uniqueness at each wave"),
    ("ScatteringTest.matched", "独立问题的对应证明", "Standalone problem"),
    ("ScatteringTest.rejected", "比较闭包的唯一性否定", "Distinct closures"),
    ("Rotating.answer", "原始命题", "Original target"),
    ("Rotating.collision", "两组障碍，同一个场", "A shared scattered field"),
    ("ScatteringTest.obstacle", "整体几何与分量拓扑", "Geometry and topology"),
    ("ScatteringTest.soundSoft", "物理方程与零边界值", "Sound-soft problem"),
    ("ScatteringTest.radiates", "一致 Sommerfeld 条件", "Uniform Sommerfeld radiation"),
    ("ScatteringTest.profile", "连续复远场", "Continuous complex far field"),
    ("Rotating.PlanarLift.Device.small_device", "固定同一套有限微盘", "One fixed finite array"),
    ("FPW.RegularInput.finite_germ", "二维完整反馈", "Planar feedback"),
    ("Rotating.PlanarLift.Device.attached_of_match", "匹配反馈与投影导数", "Matching the feedback derivative"),
    ("Rotating.Line.green_rate", "分离核的一致估计", "Separated kernel estimate"),
    ("Rotating.Line.line_green", "三维线积分与二维归一化", "Three-dimensional line integral"),
    ("Rotating.Energy.ReturnRings.weak_flux", "穿孔域弱通量", "Flux on the perforated domain"),
    ("Rotating.Energy.ReturnRings.unique", "齐次弱解唯一性", "Homogeneous uniqueness"),
    ("Rotating.Energy.ReturnRings.planar", "平面回传消去", "Planar cancellation"),
    ("Rotating.Shape.Site.build", "解析解族", "Analytic family of solutions"),
    ("Rotating.Energy.Coordinates.interior_from_energy", "内部正则性", "Interior regularity"),
    ("Rotating.Circle.OpenCylinder.extension", "达到壁面的连续性", "Continuity at the wall"),
    ("Rotating.Energy.Meridian.physical_scatter", "真实高维出射场", "Physical outgoing field"),
    ("Rotating.Shape.Spectral.corrected_an", "共轭势与临界带宽", "Weighted potential"),
    ("Rotating.Shape.Arena.Live.last_modes", "六阶末端迹", "Sixth-order terminal trace"),
    ("Rotating.Shape.Arena.input_limit", "临界带宽与形状导数收敛", "Critical width and shape derivative"),
    ("Rotating.Shape.Arena.rotate_chart", "转动与角移", "Angular covariance"),
    ("Rotating.Shape.Arena.physical_charts", "有限半径的物理读数", "Finite-radius observations"),
    ("Rotating.Shape.Arena.planar_chart", "同一装置的平面极限", "Planar identification"),
    ("Rotating.Shape.matched", "同一解族的完整匹配", "All premises supplied"),
    ("Rotating.OrbitCheck.slope_nonzero", "第一模斜率非零", "First-mode slope"),
    ("Rotating.Orbits.branch", "解析隐函数分支", "Analytic solution branch"),
    ("Rotating.Orbits.finite_walls", "实势通量和内壁解析性", "Flux and wall analyticity"),
    ("Rotating.Solid.body_admissible", "旋转障碍的几何", "Geometry of revolution"),
    ("Rotating.Solid.collision_of_charts", "精确双零壁与同场", "Two exact nodal walls"),
    ("Rotating.unit_axis_iff", "任意波数和单位方向", "Rotation and scaling"),
]

def require(ok, msg):
    if not ok:
        raise SystemExit(msg)

def compact(x):
    return json.dumps(x,ensure_ascii=False,separators=(",",":"))

def path(m):
    options=[ROOT/f"lean/{m.replace('.', '/')}.lean",ROOT/f"bridge/{m}.lean",ROOT/f"lean/check/{m}.lean"]
    found=[p for p in options if p.is_file()]
    require(len(found)==1, f"source location {m}")
    return found[0]

def read_rows(src):
    lines = src.read_text(encoding="utf-8-sig").splitlines()
    rows = [json.loads(line) for line in lines]
    require([r["id"] for r in rows] == list(range(len(rows))),"Noncontiguous record IDs")
    for r in rows:
        r["edges"] = sorted({rows[i]["name"] for i in r["uses"]})
    rows.sort(key=lambda x:(x["module"],x["name"]))
    return rows

def assemble(rows):
    inventory=json.loads(INV.read_text(encoding="utf8"))
    for name,digest in inventory.items():
        require(hashlib.sha256((ROOT/name).read_bytes().replace(b'\r\n',b'\n')).hexdigest()==digest, "Source mismatch "+name)
    audited=(ROOT/"lean/evidence/CheckPlanar.log").read_text(encoding="utf8")
    ms=sorted(set(re.findall(r"(?m)^MODULE ([\w.]+)$",audited))|{"Neutral","Match","FPW"})
    require(len(ms)==475 and len(rows)==11790,"Unexpected audit size")
    src={m:path(m) for m in ms}
    lengths={m:len(p.read_text(encoding="utf-8-sig").splitlines()) for m,p in src.items()}
    d=defaultdict(list)
    for i,r in enumerate(rows):
        require(0<=r["line"]<=lengths[r["module"]],r["name"])
        d[r["name"]].append(i)
    require(len(d)==11763,"Unexpected identifier count")
    for name,ids in d.items():
        require(len({rows[i]["type"] for i in ids})==1, f"Distinct types share {name}")
        require(len({rows[i]["module"] for i in ids})==len(ids), f"Duplicate within module {name}")
    for i,r in enumerate(rows):
        r["id"]=i
        r["uses"]=sorted(d[k][0] for k in r.pop("edges"))
        if len(d[r["name"]])>1:
            r["same"]=d[r["name"]]
    thms=sum(r["theorem"] for r in rows)
    require(thms==9337,"Theorem count mismatch")
    special=[]
    for name,zh,en in KEYS:
        require(len(d[name])==1, "Missing key "+name)
        special.append([d[name][0],zh,en])
    counts=Counter(r["module"] for r in rows)
    tt=Counter(r["module"] for r in rows if r["theorem"])
    meta={m:{"path":src[m].relative_to(ROOT).as_posix(),"all":counts[m],"theorems":tt[m]} for m in ms}
    summary={"modules":len(meta),"withEntries":len(counts),"records":len(rows),"theorems":thms,
             "names":len(d),"repeatedNames":sum(len(v)>1 for v in d.values()),
             "noLine":sum(not r["line"] for r in rows),"references":sum(len(r["uses"]) for r in rows)}
    return dict(summary=summary,modules=meta,keys=special,rows=rows)

def paths(db):
    rows=db["rows"]
    root=db["keys"][0][0]
    require(rows[root]["name"]==MAIN,"Main key missing")
    q=deque([root])
    prev={root:None}
    while q:
        x=q.popleft()
        for i in rows[x]["uses"]:
            if i not in prev:
                prev[i]=x
                q.append(i)
    route={}
    for i,zh,en in db["keys"]:
        if i not in prev:
            continue
        path_ids=[]
        while i is not None:
            path_ids.append(i)
            i=prev[i]
        route[rows[path_ids[0]]["name"]]=path_ids[::-1]
    for name,_,_ in KEYS[10:]:
        require(name in route, "No proof dependency path to "+name)
    return route

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true",help="verify files and source hashes")
    parser.add_argument("--input",type=Path,default=ROOT/"lean/record/decls.jsonl")
    args=parser.parse_args()
    if args.check and not args.input.exists():
        db=json.loads((CAT/"declarations.json").read_text(encoding="utf8"))
        rows=db["rows"]
        for r in rows:
            r["edges"]=[rows[i]["name"] for i in r["uses"]]
    else:
        rows=read_rows(args.input)
    db=assemble(rows)
    db["routes"]=paths(db)
    blob=compact(db)
    template=(ROOT/"tools/search.template.html").read_text(encoding="utf8")
    body=template.replace("@@DATA@@",blob.replace("<","\\u003c").replace(">","\\u003e").replace("&","\\u0026"))
    report=["# Source locations · 声明所在文件","",
            "[Offline search · 离线检索](search.html) · [JSON](declarations.json) · [Imports · 导入关系](../docs/modules.md)","",
            "| Module · 模块 | All · 声明 | Theorems · 定理 |","| --- | ---: | ---: |"]
    for m,r in db["modules"].items():
        report.append(f"| [{m}](../{r['path']}) | {r['all']} | {r['theorems']} |")
    for name,s in [("declarations.json",blob+"\n"),("search.html",body),("modules.md","\n".join(report)+"\n")]:
        target=CAT/name
        if args.check:
            require(target.read_bytes()==s.encode("utf8"),f"Stale catalogue {name}")
        else:
            target.write_bytes(s.encode("utf8"))
    print(db["summary"],len(db["routes"]),"key paths")

if __name__ == "__main__":
    main()
