"""Verify local references, PDF structure, contents and figures."""
import re
import subprocess
import sys
from pathlib import Path
import pymupdf as pdf

root = Path(__file__).resolve().parents[1]
docs = root / 'docs'
subprocess.run([sys.executable, '-I', '-B', root/'tools/catalog.py', '--check'], check=True)
subprocess.run([sys.executable, '-I', '-B', root/'tools/build_index.py', '--check'], check=True)
names = [*root.glob('README*.md'),*docs.glob('*.md'),*(root/'tools').glob('*.md'),
         *(root/'lean').glob('*.md'), *(root/'bridge').glob('*.md'),
         *(root/'lean/evidence').glob('*.md'), *(root/'catalog').glob('*.md'),
         *(root/'supplement').glob('*.md')]
links = 0
for path in names:
    text = path.read_text(encoding='utf-8-sig')
    assert text.count('~~~') % 2 == 0 and text.count(chr(96)*3) % 2 == 0, path
    assert not re.search(r'[CE]:[/\\]|\\Users\\|\.codex',text),path
    delim = chr(96)
    text = re.sub(delim*3 + r'.*?' + delim*3, '', text, flags=re.S)
    text = re.sub(delim + r'.*?' + delim, '', text)
    for ref in re.findall(r'\]\(([^)\s]+)\)', text):
        if ref.startswith(('https://','#')):
            continue
        target = (path.parent / ref.split('#')[0]).resolve()
        assert target.is_relative_to(root) and (target.is_dir() if ref.endswith("/") else target.is_file()),(path,ref)
        links += 1
print('Local Markdown links',links)

def readable(page):
    text = page.get_text()
    assert text.strip() and '\ufffd' not in text, (page.parent.name,page.number)
    for x0,y0,x1,y1,*_ in page.get_text('words'):
        assert x0 >= -1 and x1 <= page.rect.width+1 and y0>=-1 and y1<=page.rect.height+1, (
            page.parent.name,page.number,x0,x1,y0,y1)

def cleaned(s):
    t = ''.join(x for x in s.lower() if x.isalnum())
    return t.replace('ﬁ','fi').replace('ﬀ','ff').replace('ﬂ','fl').replace('²','2').replace('¹','1')

def outlines(d):
    pages=[cleaned(p.get_text()) for p in d]
    outline=d.get_toc()
    assert len(outline)>=2 and outline[0][0]==1 and outline[0][2]==1, d.name
    assert d.metadata['title']==outline[0][1],d.name
    for level, label, num in outline:
        assert 1<=num<=len(d) and cleaned(label) in pages[num-1], (d.name,level,label,num)
    for p in d:
        for link in p.get_links():
            if link["kind"]==pdf.LINK_URI:
                assert link["uri"].startswith('https://'), (d.name,link)
    return len(outline)

with pdf.open(docs / 'unconditional.zh.pdf') as extra:
    for page in extra:
        readable(page)
    print('Written audit', len(extra),'pages',outlines(extra),'verified bookmarks')
for lang in ['en','zh']:
    files = sorted(docs.glob(f'*.{lang}.md'))
    assert len(files) == 10
    pages = 0
    expected = 0
    for src in files:
        tex = docs/'tex'/src.with_suffix('.tex').name
        assert tex.exists() and tex.stat().st_size
        log = src.with_suffix('.log')
        if log.exists():
            assert not re.search(r'Overfull|Missing character|^!',log.read_text(errors='replace'),re.M),log
        with pdf.open(src.with_suffix('.pdf')) as single:
            for page in single:
                readable(page)
            pages += len(single)
            expected += outlines(single)
    with pdf.open(docs/f'volume.{lang}.pdf') as book:
        toc = book.get_toc()
        assert len(book) == pages+1 and len(toc) == expected
        starts = [r[-1] for r in toc if r[0]==1]
        assert len(starts) == 10
        for level, label, num in toc:
            if level>1:
                assert cleaned(label) in cleaned(book[num-1].get_text()), (book.name,label,num)
        assert starts == sorted(set(starts)) and starts[0]==2 and starts[-1]<=len(book)
        assert starts == [l['page']+1 for l in book[0].get_links()]
        for page in book:
            readable(page)
        print(lang,'parts',len(files),'volume pages',len(book),'verified TOC links',len(starts),'bookmarks',len(toc))

for f in ['rotation','width']:
    png=pdf.Pixmap(str(docs/'figures'/f'{f}.png'))
    with pdf.open(docs/'figures'/f'{f}.pdf') as plate:
        assert len(plate)==1 and png.width>900 and png.height>300
        assert plate[0].get_drawings()
        print(f,png.width,png.height)
