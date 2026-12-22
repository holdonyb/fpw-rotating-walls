## Check the archive · 检查文件

In an unmodified checkout or unpacked source archive, run `python -I -B tools/check_release.py` from the repository root. This step uses the Python 3.11 standard library. It compares the listed files byte for byte with [SHA256SUMS](../SHA256SUMS), checks the [proof inputs](../lean/evidence/source-sha256.json) and [planar sources](../lean/planar-sources.json), then inspects the saved audit logs and index. The manifest uses LF for text. Check before rebuilding the PDFs. For kernel verification, follow [the Lean guide](../lean/README.md).

在解压出的原始目录中，先执行 `python -I -B tools/check_release.py`。程序只使用 Python 3.11 标准库。它逐项检查清单中的文件字节、证明输入、二维来源、核验日志及索引。文本按 LF 换行核对。请在重新排版前检查。数学证明由 [Lean 重编与重放](../lean/README.zh.md)另行验证。

# Building the reading set

Run the commands from the project root with Python 3.11, PyMuPDF and Tectonic. This builds the two volumes, the twenty articles and the separate Chinese proof audit. The typesetter uses the cached TeX bundle. On a new installation, populate the bundle first or remove the `--only-cached` flag for the initial typesetting run. Chinese text uses SimSun, SimHei and Microsoft YaHei on Windows, with a fallback to Noto Serif CJK SC and Noto Sans CJK SC. Fonts can change the pagination.

```powershell
python -m venv .venv
.venv/Scripts/python.exe -m pip install -r tools/requirements.txt
.venv/Scripts/python.exe -I -B tools/plates.py
$papers = Get-ChildItem docs -File | Where-Object { $_.Name -match '\.(en|zh)\.md$' } | ForEach-Object { $_.Name }
.venv/Scripts/python.exe -I -B tools/typeset.py @papers unconditional-review.md
.venv/Scripts/python.exe -I -B tools/volume.py
.venv/Scripts/python.exe -I -B tools/catalog.py
.venv/Scripts/python.exe -I -B tools/check_docs.py
```

The Markdown files are editable sources. The TeX generator supports the subset used here. The plates are computed illustrations of a meridian and an exponential weight. They contain no simulated scattering experiment. The module index lists local imports and does not verify the theorems.

# 重建中文和英文资料

在项目根目录执行上面的 PowerShell 命令。图版由几何参数式和指数权重直接生成。排版脚本使用本机字体及缓存的 TeX 资源。若离线缓存不齐，应先准备 TeX 资源。合订本以各篇 PDF 为输入，自动按实际页数重算目录和书签。核对脚本检查本地链接、各篇与合订本的页数、图版及书签。数学命题的检查另见 [Lean 说明](../lean/README.zh.md)。

## Offline readers · 离线讲解

The [interactive notes](../docs/lab.html) are a single self-contained HTML file. Recreate the [search page](../catalog/search.html) using the [catalogue instructions](../catalog/README.md). The optional browser test needs Node.js, Playwright and a Chromium browser. With Playwright available in the local Node environment, run `node tools/test_readers.cjs`. Set `ROTATING_BROWSER=chrome` to use an installed Chrome. The test launches an isolated offline context.

[双语交互讲解](../docs/lab.html)使用单一 HTML 文件。[证明索引](../catalog/README.zh.md)从 Lean 声明的本机导出重建。可选的浏览器测试使用 Node.js、Playwright 和 Chromium。测试在独立的离线环境中核对中英文、四种屏幕宽度、探针读数、带宽倍数、核递推以及检索过滤与跳转。
