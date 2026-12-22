"""Merge the ten parts, add page labels, clickable contents and bookmarks."""
from pathlib import Path
import pymupdf as pdf

parts = [
  [
    "results",
    "结论及适用范围",
    "Claim and scope"
  ],
  [
    "background",
    "一束波能告诉我们什么",
    "What one wave can tell us"
  ],
  [
    "school",
    "高中读本",
    "School reader"
  ],
  [
    "college",
    "本科读本",
    "Undergraduate reader"
  ],
  [
    "proof",
    "分步证明讲解",
    "Proof walkthrough"
  ],
  [
    "paper",
    "论文与证明",
    "Paper and proof"
  ],
  [
    "supplement",
    "三维端点估计补遗",
    "Endpoint estimate in dimension three"
  ],
  [
    "review",
    "五个反方检查",
    "Five challenges to the proof"
  ],
  [
    "lean",
    "形式化证明导读",
    "Reading the Lean proofs"
  ],
  [
    "history",
    "构造与修订记录",
    "Development and corrections"
  ]
]
docs = Path(__file__).resolve().parents[1] / "docs"
navy, green, red = (0.08, 0.18, 0.27), (0, 0.40, 0.36), (0.61, 0.24, 0.08)

def torus(page, x0, y0):
    """Orthographic projection of a solid torus on the cover."""
    from math import sin, cos, tau
    def point(i, j):
        u, v = tau*i/72, tau*j/20
        x = (55 + 14*cos(v))*cos(u)
        y = (55 + 14*cos(v))*sin(u)
        z = 14*sin(v)
        h = 0.48*y - 0.8773*z
        depth = 0.8773*y + 0.48*z
        return (x0 + .9798*x + .20*h, y0 - .20*x + .9798*h), depth
    panels = []
    for i in range(72):
        for j in range(20):
            u, v = tau*(i+.5)/72, tau*(j+.5)/20
            if .8773*sin(u)*cos(v)+.48*sin(v) <= 0:
                continue
            cell = [point(i+di,j+dj) for di,dj in ((0,0),(1,0),(1,1),(0,1))]
            corners, heights = zip(*cell)
            k = .55+ .35*sin(v) - .10*cos(u)*cos(v)
            fill = tuple((1-k)*a+k*b for a,b in zip((.16,.48,.50),(.94,.98,.95)))
            panels.append((sum(heights), i, j, corners, fill))
    for _,i,j,corners,fill in sorted(panels):
        page.draw_polyline(corners, color=fill, fill=fill, width=.35, closePath=True)
        if i%4==0:
            page.draw_line(corners[0],corners[3],color=green,width=.45)
        if j%4==0:
            page.draw_line(corners[0],corners[1],color=green,width=.45)


def volume(lang):
    zh = lang == "zh"
    titles = [r[1 if zh else 2] for r in parts]
    doc = pdf.open()
    front = doc.new_page(width=595.28, height=841.89)
    def write(x,y,t,size,col=navy,bold=False):
        family = 'china-s' if any(ord(c)>255 for c in t) else ('hebo' if bold else 'helv')
        front.insert_text((x,y),t,fontsize=size,fontname=family,color=col)
    front.draw_rect(pdf.Rect(0,0,front.rect.width,8),color=None,fill=green)
    torus(front,463,104)
    write(54,55,'SINGLE-WAVE SCATTERING     /     n = 3, 4, ...',10,green,True)
    write(54,111,'单平面波与旋转双壁' if zh else 'Rotating two nodal walls',27,navy,True)
    write(54,146,'多分量声软障碍的非唯一性' if zh else 'Nonuniqueness for sound-soft obstacles',14)
    front.draw_line((54,177),(540,177),color=green,width=1.2)
    if zh:
        write(54,208,'书面证明与',14,green,True)
        write(129,208,'Lean 4',14,green,True)
        write(179,208,'形式化',14,green,True)
    else:
        write(54,208,'Mathematical proof and Lean 4 formalization',14,green,True)
    write(54,235,'多分量障碍的主定理已通过内核重放。' if zh else 'Kernel replay passed for the multi-component theorem.',12)
    write(54,288,'目录' if zh else 'Contents',17,navy,True)
    write(495,288,'页码' if zh else 'Page',11,green)
    outline, starts = [], []
    for i,(key,_,_) in enumerate(parts):
        with pdf.open(docs / f'{key}.{lang}.pdf') as d:
            offset = len(doc)
            starts.append(offset+1)
            outline.append([1,titles[i],offset+1])
            for level, label, page in d.get_toc():
                if level > 1:
                    outline.append([level,label,page+offset])
            doc.insert_pdf(d)
    front = doc[0]
    for i,(title,num) in enumerate(zip(titles,starts)):
        y = 329+40*i
        if i in (5,8):
            front.draw_rect(pdf.Rect(49,y-22,540,y+12),color=None,fill=(.933,.970,.961))
        write(54,y,f'{i+1:02d}',11,green,True)
        write(96,y,title,14)
        write(504,y,str(num),12,navy,True)
        front.draw_line((54,y+13),(540,y+13),color=(0.81,0.87,0.87),width=.55)
        front.insert_link(dict(kind=pdf.LINK_GOTO, **{'from':pdf.Rect(52,y-20,540,y+12)},
                               page=num-1,to=pdf.Point(0,0)))
    write(54,752,'点按目录跳转。书签可直达各节。' if zh else 'Select a part above or use the bookmarks to jump to a section.',10,green)
    write(54,775,'各篇保留独立页码，目录使用合订页码。' if zh else 'Each part retains its own folios. Contents use volume page numbers.',10,green)
    doc.set_toc(outline)
    doc.set_metadata({'title':'单平面波与旋转双壁' if zh else 'Rotating two nodal walls',
                      'subject':'Single incident plane wave, sound-soft obstacles, Lean 4'})
    out = docs / f'volume.{lang}.pdf'
    doc.save(out,garbage=4,deflate=True,no_new_id=True)
    doc.close()
    with pdf.open(out) as check:
        assert check.get_toc()==outline
        assert [link["page"]+1 for link in check[0].get_links()]==starts
        print(out.name,len(check),'pages',len(outline),'bookmarks')

if __name__ == '__main__':
    volume('zh')
    volume('en')
