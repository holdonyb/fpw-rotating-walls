# Which components move? · 哪些分量改变了

The [statement](CommonStatement.lean) imports only the [independent scattering problem](../lean/check/Neutral.lean). The theorem `ScatteringTest.with_shared_components` in [Labelled](Labelled.lean) proves it. The original [target](../lean/Rotating/Contract.lean) and [acceptance test](../lean/CheckAnswer.lean) remain separate.

[加强命题](CommonStatement.lean)只导入[独立散射定义](../lean/check/Neutral.lean)。[证明](Labelled.lean)中的 `ScatteringTest.with_shared_components` 直接给出这个命题。[原始类型](../lean/Rotating/Contract.lean)和[验收文件](../lean/CheckAnswer.lean)保留原样。

$$
\exists m\in\mathbb N_{>0}\quad \forall n\ge3\quad \forall k>0\quad \forall d\in S^{n-1}\quad
\exists H,O,(P_i)_{i<m},s,F.
$$

$$
B=\bigcup_{i<m}P_i\ne\varnothing,\qquad
D=H\cup B,\qquad E=O\cup B,\qquad \overline H\subsetneq O.
$$

Both obstacles have $m+1$ components. Each component is a bounded connected open set with regular real analytic boundary, homeomorphic to the product of an open disk and $S^{n-2}$. The closures in each configuration are pairwise disjoint. Both exteriors are path connected. A single scattered field $s$ with continuous profile $F$ works in both configurations. The positive integer $m$ is fixed first. The sets and the fields may depend on the dimension and illumination.

两组障碍各有 $m+1$ 个分量。每个分量是有界连通开集，边界正则实解析，内部同胚于开圆盘与 $S^{n-2}$ 的乘积。同一组内的闭包两两分离，两个外部都道路连通。两次实验共用一个散射场 $s$ 和一个连续远场 $F$。量词顺序只固定公共分量数，允许几何位置、形状和场依赖维数及入射波。

## Following the labels · 如何追踪分量

1. [Layout](../bridge/WarpLayout.lean) uses `none` for the center and `some j` for the passive disk with index $j$. Changing the central radius leaves the passive families definitionally equal. The deformed inner closed disk lies in the deformed outer open disk because both use the same homeomorphism.
2. [Shared](Shared.lean) retains this information in the local field construction. In `labelled_components`, the preimage formula for closure is used only after every profile is shown to stay away from the rotation axis. The same coordinate change pulls back both obstacles.
3. [Labelled](Labelled.lean) fixes the finite apparatus first. Its `fixed_count` theorem selects the number of passive disks before quantifying over the dimension. The last proof uses the strict inclusion of the two obstacle closures to exclude $O\subseteq\overline H$.
4. [CheckShared](CheckShared.lean) verifies the original type, the independent statement and the stronger statement together. It adds 3 modules and 27 theorem declarations to the scope of the two previous audits. These additional declarations are outside the original proof catalogue. See [instructions](../lean/README.md) and [output](../lean/evidence/CheckShared.log).

1. [二维布置](../bridge/WarpLayout.lean)用 `none` 表示中央分量，用 `some j` 表示第 $j$ 个被动微盘。替换中央半径时，其他指标对应的集合按定义就相同。中央内外两盘使用同一个平面同胚，所以内盘闭包仍在外盘内。
2. [旋转和物理解](Shared.lean)保留这份分解。`labelled_components` 先证明每个截面都与轴分离，再用旋转体的闭包公式。改变波数和入射方向时，对所有分量使用同一个坐标变换。
3. [完成构造](Labelled.lean)中的 `fixed_count` 先选好整套装置，从而选定公共分量数。最后利用两组障碍的闭包严格嵌套，排除 $O\subseteq\overline H$。
4. [联合验收](CheckShared.lean)同时检查原类型、独立陈述和加强陈述。此项增加 3 个模块和 27 条定理声明，单独计数，原主定理的索引不包含它们。可查看[运行步骤](../lean/README.zh.md)及[输出](../lean/evidence/CheckShared.log)。

The [fresh replay of the combined root](../lean/evidence/CheckShared-fresh.log) passed. The three formulations use the same Lean kernel.

包含三种陈述的[汇总入口](CheckShared.lean)已通过[空环境重放](../lean/evidence/CheckShared-fresh.log)。这些复核使用同一个 Lean 内核。
