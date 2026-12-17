# Goldbach 三次八阶矩：短接线

## 这条接线证明什么

设 $J_{2k}(A)$ 为两组有序 $k$ 元组的 $P$-值等和碰撞数。[Goldbach 已验收的六阶矩定理](https://www.goldbach.tech/api/task?lemma=L-goldbach-polynomial-triple-collisions) 给出 $J_6(A)\le C_{P,\varepsilon}M^\varepsilon |A|^3$。可独立编译的附件先把官方的 Fin 3 → ↥A 转为 Fintype.piFinset 计数。

若 $r(t)$ 是三元组和的表示数，固定第四坐标 $a,b\in A$ 后，碰撞数为 $\sum_t r(t-P(a))r(t-P(b))$。两个序列的平方和都等于 $J_6(A)$，故由 Cauchy–Schwarz，每一对 $(a,b)$ 的贡献不超过 $J_6(A)$。Lean 中以逐项平方差证明同一估计。因此 $J_8(A)\le |A|^2J_6(A)$，原题的跨侧不交且非置换八元组只是其中一个子集。实际上不需要原题的 $|A|^3>M^\varepsilon$ 或 $\varepsilon\le1$。

## 和 C49–C54 是否是同一个证明

- **末端相同。** 六阶矩推出八阶矩与冻结命题，是原稿的同一条计数归约；接线可用官方定理替换原稿对六阶矩的整个上游推导。
- **上游不同。** 原稿先对全正号 (P(x)+P(y)+P(z)=t) 建立剔除固定代数例外集后的逐点界，用相对对角线吹起、Fujino 消没和有界次数的截断 Vojta 不等式，再降到曲线。官方代码从混合号 (P(x)+P(y)-P(z)=t) 出发，取算术极限并用同余网格、Jacobian 和对数微分证书排除反证序列。曲线分亏格以及一极点有理曲线的排除与原稿最接近，但不是原稿的几何高度证明。
- **不能倒推 C49.2。** 六阶矩是平均平方界，不会自动给出全正号的、剔除同一个固定代数例外集之后的逐目标 $M^\varepsilon$ 界。官方内部混合号逐点界目前只控制其声明中的正坐标范围，不能直接从符号改写推得 C49.2。

官方源码：[入口](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/PolynomialTripleCollisions.lean)、[MixedLevel](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/PolynomialTripleCollisions/MixedLevel.lean)、[Limit](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/PolynomialTripleCollisions/Limit.lean)、[LowGenus](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/PolynomialTripleCollisions/LowGenus.lean)。

## 投稿边界

这不是正式投稿压缩包。原稿登记的是 `L-goldbach-cut-a43c2fd087dabd42986042c7`；平台公开汇总中仍有该号的 `working` 记录，但 CLI 的 `prepare` 返回 `unknown_gap`，单题接口也未提供冻结类型或允许导入列表。这里忠实接的是原稿结论，不宣称匹配服务器当下的冻结类型。相关的 [平台八阶矩任务](https://www.goldbach.tech/api/task?lemma=L-goldbach-polynomial-eighth-moment-support) 已标为通过。

如果平台恢复该题或给出替代任务，应先抓取其冻结文本，确认允许导入已验收的 `Conjectures.Goldbach.PolynomialTripleCollisions`，再按分配的 `lean/Conjectures/…/Task….lean` 路径放置入口。多文件中每个辅助模块要从入口可达，且位于同名辅助目录。最后按 [官方 CLI](https://github.com/Goldbach-Proofs/goldbach-proofs-cli) 运行 `submit-gap … --dry-run --leck --project ./lean`；此命令预检、不上传。

## 文件与本地核查

- `GoldbachShortBridge.lean`：直接导入官方八阶矩模块的计数子文件，重用已有的 $J_6\to J_8$ 及积分到计数的桥接。不需要导入八阶主定理或次数 ≥4 的证明。
- `GoldbachPortableBridge.lean`：只用 mathlib，自带离散计数接线，不依赖官方八阶模块。最后的 `example` 用官方 API 的原样六阶矩声明检查了接口类型。此版本在 Lean 4.36.0 / mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 编译通过；公理检查仅为 `propext`、`Classical.choice` 和 `Quot.sound`。它把已经验收的上游定理作为显式参数，不把它声明成 Lean 公理。
- 短版检验：在同一版本的 Lean 中，重编官方原样的 EightMomentBridge 计数段并接上线上的六阶矩类型，短接线通过，公理检查同上。短版可在已经构建上游计数模块的官方 checkout 中运行 lake env lean GoldbachShortBridge.lean。没有重编官方六阶矩的整棵证明依赖，也没有执行服务器预检或正式提交。
