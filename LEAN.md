# 两篇札记与 Lean 文件的对照

以下列出随稿件发布的核查材料及其覆盖范围。Lean 编译状态来自原核查记录，首版发布前复跑了 SymPy 计算。

## 第一篇：三个正整数立方和的极大表示数、尾分布与高阶矩

见 [PDF](three_positive_cubes.pdf) 和 [TeX](three_positive_cubes.tex)。第 10 节附有 [SymPy 精确消元脚本](verify_degree5.py)，其中两项结式在发布前复算通过。Mahler 族的格点计数、极值、尾分布及高阶矩等正文结论未附 Lean 证明。

## 第二篇：稀疏支持上的多项式临界矩

见 [PDF](cubic_sparse_support_moments.pdf) 和 [TeX](cubic_sparse_support_moments.tex)。

| 正文 | 已通过的文件 | 验证到哪一步 |
| --- | --- | --- |
| §2 的 (2.1)、§3 的 (3.9) | [CubicVojtaCore.lean](lean/vojta/CubicVojtaCore.lean) | 核对截断计数、判别式归一化及次数界；把给定的高度上界合成为 (3.9)。将截断 Vojta 定理作为显式输入，未验证如何构造吹起、除子或所需高度估计。 |
| §3 相对对角线 | [DiagonalHeights.lean](lean/counting/DiagonalHeights.lean)、[PrimeAvoidance.lean](lean/counting/PrimeAvoidance.lean) | 数值不等式、有限约化类计数；给定排除素数的对数预算后选择良素数。 |
| §3–4 乘积上的求值 | [ProductEvaluation.lean](lean/counting/ProductEvaluation.lean) | 已知单坐标求值能检测系数时，推出在笛卡尔积上的求值也能检测系数。不证明纤维积坐标环的逐坐标取余式或求值矩阵的子式存在。 |
| §6 排除一极点曲线 | [VerticalTangent.lean](lean/counting/VerticalTangent.lean) | 给定满射切映射和非退化形式时的线性代数；不构造曲线族正规化或对数余切正合列。 |
| §7 均值估计及其推论 | [Counting.lean](lean/counting/Counting.lean)、[GoldbachPortableBridge.lean](lean/goldbach/GoldbachPortableBridge.lean)、[GoldbachShortBridge.lean](lean/goldbach/GoldbachShortBridge.lean) | 例外点分解及由逐纤维界推出六阶计数的有限计数步骤；以及由六阶矩推八阶矩和冻结命题的两份接线。Goldbach 的上游证明不同，不能反推 C49.2。 |

CubicVojtaCore.lean 按原记录用 Lean 4.34.1、Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612、OpenAI 上游 d8a83e95f2784780115951f4e26343f0de305676 的 Statements 编译，见 [核查日志](lean/vojta/verification.txt)。在对应的上游 checkout 的 lean/ 目录执行 lake build +OAI.NumberTheory.Vojta.Statements，再用 lake env lean CubicVojtaCore.lean 检查复制到该目录的文件。

`lean/counting/` 五份文件仅依赖 Mathlib，编译状态沿用原核查记录。`lean/goldbach/` 的两份接线按原记录使用 Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 核查。短版需要原验收模块的计数子文件，具体命令见 [接线说明](lean/goldbach/README.md)。核查范围限于接线及其接口，上游六阶矩证明的全链未在这里重编。

**待完成的形式化。** 原稿固定例外集之外的逐点界（C49.2）尚未在 Lean 中闭合。第二篇 §9 的系数一致性、支持压缩和拟阵加权结果未附 Lean 证明。
