# 本地验收记录

- 范围：五边彩虹简单路径，不包含六边情形。未初始化 Git、未连接远程、未发布。
- Lean 4.14.0 (410fab728470, Windows x86-64)，无 Mathlib 或其他 Lake 依赖；源码只导入 Init 和本项目模块。
- `.\verify.ps1 -Clean`：退出码 0。清掉生成物后依次编译 10 个模块，再逐个执行 Lake 构建目标和 `lake build`，最后检查 `Audit.lean`。五种禁止标记与导入范围扫描通过。
- 每个 Lean 编译单线程，Lean 分配限额 1024 MiB；直接编译额外监控进程峰值工作集。干净复核中直接 Lean 峰值最大 150.9 MiB，出现在 UnifiedCase；审计峰值 123.7 MiB。Lake 自身工作集单独记录，不把它当作 Lean 子进程峰值。细目见 `.build-logs/peak-working-set.csv`。
- 审计共 30 条声明；依赖只在标准集合 `propext`、`Classical.choice`、`Quot.sound` 内。两个主定理均在 `--trust=0` 下通过：
  - `RainbowFive.Graph.rainbow_five_of_average`：非空有限简单二分图、不含 K₂,₃、正常染色，且度数和至少为顶点数的 5 倍，推出彩虹五边简单路径。
  - `RainbowFive.Graph.rainbow_five_in_cube`：任意维超立方体子图；嵌入只须保持边，且在列出的顶点上单射，不要求诱导。
- `Graph.HasFive` 量化一条长度为 6 的顶点列表；列表无重复、相邻点真有边、五个相邻边色互异。Graph 保证边的端点属于顶点列表。自然数仅作颜色标签，不限颜色数，也不限颜色跨维度使用。
- 模块对应：Basic（模型）、Counting（剥皮及不交亏损）、Palette（排除指定颜色的计数）、Paths（彩虹四环限制和最小度 5 防撞点）、SquareCase（A）、UnifiedCase（B，合并 B1/B2 的第二高点排除）、Local（构造互斥配组的候选集合）、Density（一般图主定理）、Cube（奇偶性、共同邻点及推论）。形式化合并了手稿 B1/B2 的部分分支，但未增加假设。
- 中英论文已编译：英文 4 页、中文 3 页。逐页检查无裁切、重叠或缺字；两篇及手稿的 Case B2 均写明颜色 2 分支矛盾、颜色 1 分支等于 a。重建用 `paper/Build-Papers.ps1`（如本机配置不同，见脚本参数）。
- 署名 thriller1982；代码 MIT，论文和文档 CC BY 4.0。历史云端 ZIP 原样保留。新版文件校验见 `SHA256SUMS.txt`。
