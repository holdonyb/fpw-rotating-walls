# 单平面波与旋转双壁

[English](README.md) · [中文论文](docs/paper.zh.pdf) · [中文合订本](docs/volume.zh.pdf) · [英文合订本](docs/volume.en.pdf) · [Lean 核验](lean/README.zh.md)

**下载 v1.0.0** · [源码和全部资料](https://github.com/holdonyb/fpw-rotating-walls/releases/download/v1.0.0/fpw-rotating-walls-1.0.0.zip) · [中文合订本](https://github.com/holdonyb/fpw-rotating-walls/releases/download/v1.0.0/volume.zh.pdf) · [交互讲解](https://github.com/holdonyb/fpw-rotating-walls/releases/download/v1.0.0/lab.html) · [定理检索](https://github.com/holdonyb/fpw-rotating-walls/releases/download/v1.0.0/search.html)

解压后，在根目录执行 `python tools/check_release.py` 可按 [SHA256SUMS](SHA256SUMS) 核对文件。核验数学证明请按 [Lean 说明](lean/README.zh.md)重编和重放。

**任意给定维数 $n\ge3$、波数 $k>0$ 和单位方向 $d$，都存在两组不同的有界声软障碍，使同一束单位平面波 $e^{ikd\cdot x}$ 在全部观测方向上产生完全相同的复远场。** 允许有限多个分量。每组内各分量的闭包两两分离，边界正则实解析，两组障碍的外部都连通。

![子午截面绕轴旋转成三维环形分量](docs/figures/rotation.png)

如果总场在内壁外面另一张闭曲面上也处处为零，就把中央分量扩大到那张曲面，保留其余被动分量。原来的总场限制到新的外域，在每一堵墙上仍然为零。证明的难点在于，只用给定的这一束波，在有限旋转半径上同时得到两张精确零壁，并满足真实出射条件。

每个分量同胚于 $B^2\times S^{n-2}$，三维时是实心环面的内部。**这里只有多分量类的非唯一性结论。单个连通障碍、全部分量同胚于球的情形仍需另证。** 所构造的障碍可以随给定入射波而变。上图说明几何关系，未使用数值散射解。

[公共分量的加强定理](supplement/Labelled.lean)还能先固定一个正整数 $m$。此后无论指定哪一维、哪一束波，两组障碍都可各由 $m+1$ 个分量组成。其中 $m$ 个逐一相同，只把一个中央分量换大。[独立命题](supplement/CommonStatement.lean)把这个量词顺序和每个分量的条件写全了。

## 怎样核对

- 先看[只导入 Mathlib 的独立问题](lean/check/Neutral.lean)。[对应证明](lean/check/Match.lean)使用 Mathlib 的拉普拉斯算子和单位球面上的一致收敛。
- 把[原始陈述](lean/Rotating/Contract.lean)与[无条件主定理](bridge/AllDimensions.lean)对照。[验收文件](lean/CheckAnswer.lean)要求 `Rotating.all_dimensions` 直接具有原始类型。
- [核验记录](docs/verification.md)逐项标出证据。[检查输出和源码哈希](lean/evidence/README.md)可供比对，也可以[重编并重放](lean/README.zh.md)。原始主定理与独立表述都已通过 Lean 4.31.0 从空环境重放。
- [二维项目](https://github.com/holdonyb/fpw-two-walls)提供有限微盘装置。本仓库收录所需的[154 份二维源码](lean/planar-sources.json)。先固定整套微盘，再选择更大的旋转半径。这两个半径在证明中承担不同作用。

## 可以直接操作的讲解

下载仓库后，在浏览器里打开[双语交互讲解](docs/lab.html)。可以切换环形分量、移动探针，调节临界带宽，还可以试着颠倒七维降维公式的顺序。页面离线运行，其中的驻波和环面是讲解用的模型。

[离线定理检索](catalog/search.html)收录 11,790 条声明。输入“临界带宽”或 `physical_scatter`，可看类型、直接依赖、引用该条的声明以及重点条目与主定理之间的路径。[目录说明](catalog/README.zh.md)解释同名项、自动生成项和源码行号。

## 阅读顺序

想先理解为什么能够换墙，从第 3 篇开始。想看怎样降为二元问题，从第 4 篇开始。第 6 篇给出书面证明，第 7 至 9 篇可供复核。中英文稿主题对应，中文论文包含更多中间计算。合订本附可点击的目录和分节书签。

| 序号 | 文章 | 阅读 | 源码 |
| --- | --- | --- | --- |
| 1 | [结论及适用范围](docs/results.zh.md) | [PDF](docs/results.zh.pdf) | [TeX](docs/tex/results.zh.tex) |
| 2 | [一束波能告诉我们什么](docs/background.zh.md) | [PDF](docs/background.zh.pdf) | [TeX](docs/tex/background.zh.tex) |
| 3 | [高中读本](docs/school.zh.md) | [PDF](docs/school.zh.pdf) | [TeX](docs/tex/school.zh.tex) |
| 4 | [本科读本](docs/college.zh.md) | [PDF](docs/college.zh.pdf) | [TeX](docs/tex/college.zh.tex) |
| 5 | [分步证明讲解](docs/proof.zh.md) | [PDF](docs/proof.zh.pdf) | [TeX](docs/tex/proof.zh.tex) |
| 6 | [论文与证明](docs/paper.zh.md) | [PDF](docs/paper.zh.pdf) | [TeX](docs/tex/paper.zh.tex) |
| 7 | [三维端点估计补遗](docs/supplement.zh.md) | [PDF](docs/supplement.zh.pdf) | [TeX](docs/tex/supplement.zh.tex) |
| 8 | [五个反方检查](docs/review.zh.md) | [PDF](docs/review.zh.pdf) | [TeX](docs/tex/review.zh.tex) |
| 9 | [Lean 证明导读](docs/lean.zh.md) | [PDF](docs/lean.zh.pdf) | [TeX](docs/tex/lean.zh.tex) |
| 10 | [构造与修订记录](docs/history.zh.md) | [PDF](docs/history.zh.pdf) | [TeX](docs/tex/history.zh.tex) |

## 补充材料

[无条件书面核验](docs/unconditional-review.md)另有[八页 PDF](docs/unconditional.zh.pdf)和 [TeX 源码](docs/tex/unconditional.zh.tex)。[外问题反方审查](docs/exterior-audit.md)、[四环书面推导](docs/weak-to-physical.md)及[从能量解到物理场](docs/energy-to-chart.md)说明论文与形式化路线各自的构造。另见[模块索引](docs/modules.md)和[排版步骤](tools/README.md)。

本项目使用了 AI 辅助研究。证明、复核笔记和核验运行均来自本项目，尚未经过外部同行评议。
