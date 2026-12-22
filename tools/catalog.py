"""Build a module map from imports. It is navigation, not proof evidence."""
from pathlib import Path
import re
import sys
import tomllib

root = Path(__file__).resolve().parents[1]
src = root / 'lean'
modules = {p.relative_to(src).with_suffix('').as_posix().replace('/', '.'):p
           for package in ['Rotating','FPW','Exterior']
           for p in sorted((src/package).glob('*.lean'))}
libs = tomllib.loads((src / 'lakefile.toml').read_text(encoding='utf8'))['lean_lib']
for lib in libs:
    if lib["name"] == "Independent":
        continue
    for name in lib.get("roots", []):
        modules[name] = (src / lib.get("srcDir", ".") / (name + ".lean")).resolve()
modules['Exterior'] = src / 'Exterior.lean'
modules['Rotating'] = src / 'Rotating.lean'

def link(k):
    return f'[{k}](../{modules[k].relative_to(root).as_posix()})'

def imports(k):
    raw = modules[k].read_text(encoding='utf-8-sig')
    return [key for key in re.findall(r'(?m)^import ([\w.]+)', raw) if key in modules]

seen = set()
def visit(k):
    if k in seen:
        return
    seen.add(k)
    for sub in imports(k):
        visit(sub)

visit('AllDimensions')
visit('Rotating')
visit('TracePull')
visit('RellichCircle')
visit('CircleBalance')
visit('Mollify')
visit('ChartCollars')
visit('FlatState')
visit('CurveField')
visit('LogCollar')
visit('CurveSmooth')
for name in re.findall(r'(?m)^import ([\w.]+)', (root/'bridge/CheckPlanar.lean').read_text(encoding='utf8')):
    visit(name)
assert seen == set(modules), set(modules) - seen
lines = ["# Lean modules · 模块索引","",
         "Only local imports are listed. The table describes the source graph. See the [verification guide](../lean/README.md) for the scope of kernel checks.","",
         "仅列本地依赖。核验范围见[中文说明](../lean/README.zh.md)。","",
         "| Module · 模块 | Direct imports · 直接导入 |","| --- | --- |"]
for k in modules:
    lines.append(f"| {link(k)} | {', '.join(map(link,imports(k))) or '—'} |")
out = root/'docs/modules.md'
v = '\n'.join(lines)+'\n'
if '--check' in sys.argv:
    assert out.read_text(encoding='utf8') == v, 'Rebuild docs/modules.md'
else:
    out.write_text(v,encoding='utf8',newline='\n')
print('Reachable local modules',len(modules))
