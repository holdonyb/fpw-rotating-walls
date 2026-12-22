"""Convert the GitHub math Markdown subset here to stand-alone XeLaTeX."""
import re, subprocess, sys
from pathlib import Path
D=Path(__file__).resolve().parents[1]/'docs'
T=D/'tex'
T.mkdir(exist_ok=True)
pre=r"""\documentclass[11pt,a4paper]{article}
\usepackage{fontspec}
@CJK@
\usepackage{amsmath,amssymb,graphicx,xcolor,fancyhdr,hyperref}
\providecommand{\mathscr}{\mathcal}
\usepackage[margin=22mm,headheight=18pt]{geometry}
\definecolor{deep}{HTML}{142E46}
\definecolor{sea}{HTML}{00685E}
\definecolor{redwood}{HTML}{AB4B15}
\hypersetup{pdfauthor={},colorlinks=true,urlcolor=sea,linkcolor=sea}
\pagestyle{fancy}\fancyhf{}
\fancyhead[L]{\color{sea}\sffamily DOUBLE WALLS  /  $n\ge3$}
\fancyhead[R]{\color{deep}\small\sffamily @ID@}
\fancyfoot[R]{\color{sea}\sffamily\bfseries\thepage}
\setlength{\parindent}{0pt}\setlength{\parskip}{4pt plus 1pt}
\setlength{\emergencystretch}{3em}\raggedbottom
\clubpenalty=9500\widowpenalty=9500\displaywidowpenalty=9500
\hypersetup{bookmarksopen=true,bookmarksopenlevel=1,bookmarksnumbered=false}
\newsavebox{\fboxmath}
\newcommand{\eqfit}[2]{\sbox{\fboxmath}{\(\displaystyle #1\)}
\[\ifdim\wd\fboxmath>0.9\linewidth
\resizebox{.9\linewidth}{!}{\usebox{\fboxmath}}\else\usebox{\fboxmath}\fi #2\]}
\begin{document}
"""
def inline(s):
    def esc(t):
        return re.sub(r'([#%&_{}$])',r'\\\1',t).replace('≥',r'\(\ge\)').replace('→',r'\(\to\)').replace('²',r'\({}^2\)').replace('−','-')
    def piece(t):
        if t.startswith('$~'):return r'\('+t[2:-2]+r'\)'
        if t.startswith('**'):return r'\textbf{'+inline(t[2:-2])+'}'
        if t.startswith('~'):return r'\texttt{'+esc(t[1:-1])+'}'
        if t.startswith('[') and '](' in t:
            lab,link=t[1:-1].split('](',1)
            return r'\href{'+link+'}{'+inline(lab)+'}' if link.startswith('https:') else inline(lab)
        return esc(t)
    return ''.join(piece(x) for x in re.split(r'(\$~[^~]+~\$|\*\*.+?\*\*|\[[^]]+\]\([^)]+\)|~[^~]+~)',s) if x)
def build(f):
    review = f.name == 'unconditional-review.md'
    zh = '.zh.' in f.name or review
    tag = 'PROOF REVIEW' if review else f.stem.upper()
    stem = 'unconditional.zh' if review else f.stem
    section_id = 0
    body=[pre.replace('@ID@',tag).replace('@CJK@',r'\usepackage{xeCJK}\IfFontExistsTF{SimSun}{\setCJKmainfont[BoldFont=SimHei]{SimSun}\setCJKsansfont{Microsoft YaHei}}{\setCJKmainfont{Noto Serif CJK SC}\setCJKsansfont{Noto Sans CJK SC}}' if zh else '')]
    raw=f.read_text(encoding='utf-8-sig').replace(chr(96),'~')
    for idx,part in enumerate(raw.split('~~~')):
        if idx%2:
            e=part.removeprefix('math').strip()
            tag=re.search(r'\\tag\{[^}]+\}',e)
            body.append(r'\eqfit{'+(e.replace(tag[0],'') if tag else e)+'}{'+(tag[0] if tag else '')+'}')
            continue
        for line in part.splitlines():
            t=line.strip()
            if not t or t=='---':continue
            if t.startswith('#'):
                level=len(t)-len(t.lstrip('#'))
                title=inline(t[level:].strip())
                section_id += 1
                mark = t[level:].strip().replace('$~C^1~$', 'C1').replace('$~H^s~$', 'Hs')
                mark = re.sub(r'([#%&_{}$])',r'\\\1',mark)
                if level == 1:
                    body.append(r'\hypersetup{pdftitle={'+mark+'}}')
                bookmark = r'\pdfbookmark['+str(level-1)+']{'+mark+'}{part'+str(section_id)+'}'
                body.append(r'\par\bigskip\leavevmode'+bookmark+r'{\sffamily\bfseries\color{'+('deep' if level==1 else 'sea')+'}'+['',r'\LARGE ',r'\Large ',r'\large ',r'\large '][min(level,4)]+title+r'\par}\nopagebreak')
            elif t.startswith('!['):
                path=t.split('](')[1][:-1].replace('.png','.pdf')
                body.append(r'\begin{center}\includegraphics[width=.96\linewidth]{../'+path+r'}\end{center}')
            elif t.startswith('|'):
                if '---' not in t: body.append(r'\par\small '+inline(t.strip('|').replace('|','  /  '))+r'\par\normalsize')
            else: body.append((r'\textcolor{sea}{\(\bullet\)} ' if t.startswith('- ') else '')+inline(t.removeprefix('- '))+r'\par')
    tex=T/(stem+'.tex')
    tex.write_text('\n'.join(body)+r'\end{document}'+'\n',encoding='utf8',newline='\n')
    subprocess.run(['tectonic','--only-cached','--keep-logs','--outdir',str(D),tex.name],cwd=T,check=True)
for arg in sys.argv[1:]: build(D/arg)
