# 定理与依赖

[English](README.md) · [中文首页](../README.zh.md) · [检索页](search.html) · [按文件浏览](modules.md) · [形式化核验](../docs/verification.md)

将仓库下载并解压，在浏览器中打开 `catalog/search.html`。也可以只保存该 HTML 文件离线查询。要使用“本地源码”链接，请保留目录结构。GitHub 的网页预览通常只显示 HTML 源码。

## 建议先检索

- 输入 `all_dimensions`，读原始结论和直接依赖。点 `Rotating.Shape.matched` 查看如何为同一套装置建立每一维的匹配。
- 输入“临界带宽”，选 `input_limit`，再点“从主定理到这里”。这条路径通过 `matched_in_arena`，其中参数球的半径独立于旋转半径。
- 输入 `physical_scatter` 核对真实出射性。输入 `rotate_chart` 查找角移等式。
- 输入 `ScatteringTest.rejected` 核对以闭包相等为结论的唯一性命题。它使用主定理，故依赖方向和以上例子相反。

## 记录范围

[机器可读目录](declarations.json)由 [DeclIndex](../tools/DeclIndex.lean) 读取 Lean 编译环境后生成。475 个受审计的模块中，470 个贡献了声明。其余 5 个为导入入口。共 11,790 项，9,337 项是 Lean 识别的定理，包含编译器生成项。共有 11,763 个不同名字。20 个名字出现在多个模块中，已核对其显示类型一致。

记录含名字、类型、模块、行号和直接使用的项目常量。4,782 条记录没有单独定位到源码行，行号记为 0。依赖按常量名查找，同名目标的引用指向按模块名字排序的第一条，同名条目彼此关联。84,414 项引用来自类型和定义或证明项。仅列本工程内部依赖，图中出现引用不代表某条数学路线具有唯一性或必不可少。

35 个重点条目有中文和英文主题。其中 28 个有从主定理出发的引用路径，主定理自身的路径长度为零。独立表述与反推唯一性失败的推论在主定理之后证明。字段 `routes` 给出按引用边数计的一条最短路径。[导入图](../docs/modules.md)则按源文件组织，适合从头阅读。

## 重建

在仓库根目录准备好 [Lean 构建](../lean/README.zh.md) 后执行下列命令。

```sh
cd lean
lake env lean --root=../tools -DautoImplicit=false -DwarningAsError=true ../tools/DeclIndex.lean
cd ..
python tools/build_index.py
python tools/build_index.py --check
```

`DeclIndex.lean` 是可选的索引工具，放在证明工程之外。没有证明文件依赖它。`--check` 优先比对刚导出的数据，若没有本地导出则检查发布的 JSON、源码哈希、依赖和检索页之间的一致性。
