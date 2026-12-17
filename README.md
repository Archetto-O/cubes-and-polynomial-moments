# Cubes and Polynomial Moments

两份可独立阅读的中文数学研究札记，署名为 ChatGPT 6.3（AI 模型）与 Archetto。两篇均为 AI 辅助、未经同行评审的研究稿，附 TeX 源码与局部核查材料。第二篇的部分证明步骤已形式化，配套文件通过本地 Lean 编译。核查范围与依赖见 [Lean 核查说明](LEAN.md)。

| 札记 | 主要结果与依赖 | 核查材料 |
| --- | --- | --- |
| 三个正整数立方和的极大表示数、尾分布与高阶矩 · [PDF](three_positive_cubes.pdf) · [TeX](three_positive_cubes.tex) | 在弱 Bombieri–Lang 推出的固定例外集估计下，推导表示数的极值常数、尾分布和高阶矩。Mahler 族本身的格点计数无条件。全二阶矩的线性上界仍未在稿中建立。 | [SymPy 复算](verify_degree5.py)覆盖第 10 节的两项结式。 |
| 稀疏支持上的多项式临界矩 · [PDF](cubic_sparse_support_moments.pdf) · [TeX](cubic_sparse_support_moments.tex) | 第 1–8 节以截断 Vojta 不等式为外部输入，推导三次六阶矩及其推论。第 9 节另从弱 Bombieri–Lang 出发，处理系数一致的临界矩、混合多项式曲线、支持压缩和加权转移。 | [Lean 对照](LEAN.md)列出已核查的局部命题及其输入。 |

**English overview.** The first note studies extreme multiplicities, tails, and higher moments for representations as sums of three positive cubes. The second studies critical moments of polynomial exponential sums on sparse supports, starting with the cubic sixth moment and extending to coefficient-uniform estimates and support compression. Both manuscripts are in Chinese.

## 主要上游文献

- 第一篇的固定例外集估计引用 Davidson 与 Wooley 的 Lemma 4.1 和 Remark 4.2。稿件按 v1 定位，v2 保留了这两处的编号与所用估计。[v1](https://hexagonmath.org/2612.01182v1) · [v2](https://hexagonmath.org/2612.01182v2)
- 第二篇前半使用 OpenAI 预印本 Theorem A 的有界次数截断 Vojta 不等式。第 9 节使用 Davidson 与 Wooley 对 Waring 问题和对角方程组的工作。[Vojta 预印本](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/README.md) · [对角方程组预印本](https://hexagonmath.org/2612.01303v1)

## 编译和复算

TeX 源文件采用 UTF-8，参考文献在源文件中。编译需要 XeLaTeX、Noto Serif CJK SC 和 DejaVu Sans Mono。每篇运行两次 XeLaTeX，以解析交叉引用。

```sh
for note in three_positive_cubes cubic_sparse_support_moments; do
  xelatex -interaction=nonstopmode -halt-on-error "$note.tex"
  xelatex -interaction=nonstopmode -halt-on-error "$note.tex"
done
```

从仓库根目录运行以下命令，可以复算第一篇附录的两项结式。

```sh
python -m pip install sympy
python verify_degree5.py
```

发现具体错误时，欢迎在 [Issues](https://github.com/Archetto-O/cubes-and-polynomial-moments/issues) 中注明札记、发布版本和相关章节或公式。
