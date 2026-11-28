# Bounds, Restricted Classes, and Periodic Reductions for Tight Monotone Pairings in Permutations

**idyllic47 · November 28, 2026**  
[Paper (PDF)](paper/tight_pairings.pdf) · [LaTeX source](paper/tight_pairings.tex) · [Lean proof](TightPairings.lean) · [Python scripts](scripts/) · [Repository URL](https://github.com/idyllic47/tight-pairings-lean4)

Can every sufficiently long permutation be forced to contain a block of $2r$ entries partitionable into $r$ increasing pairs or $r$ decreasing pairs? The pairs may interleave and must cover every position of the block. Write $f(r,2)$ for the first forcing length, taking infinity when avoiding permutations have unbounded length. General finiteness remains open for $r\ge8$. This preliminary paper treats [Dudek, Grytczuk and Ruciński, Problem 7.4](https://doi.org/10.1007/s00026-021-00559-y).

### Lean-verified results

Put $e=r\bmod2$, $B=2r^2-3r+3-e$, $I_k=2r^2+(2k-1)r+7-6\cdot2^k-e$ and $T_r=2r(2+\lfloor(r-1)/2\rfloor)$. A witness of length $B$ proves a threshold of at least $B+1$. For restricted classes, the threshold refers only to permutations in that class.

| Result | Module | Theorem |
|---|---|---|
| Window matching, dual certificate star and variable window span | [Core](TightPairings/Core.lean) | `cover_iff_pairInvolution`, `dual_chain_star`, `span_bulge` |
| Signed-distance witness of length $B$ for $r\ge3$ | [Core](TightPairings/Core.lean) | `general_lower_bound_signed_distance`, `general_lower_bound` |
| Five-block core; seven and nine blocks give thresholds at least $2r^2-2-e$ and $2r^2+r-4-e$ for $r\ge7,8$ respectively | [IteratedBounds](TightPairings/IteratedBounds.lean) | `five_block_core_avoids`, `seven_block_lower_bound`, `nine_block_lower_bound` |
| Lengths 94 and 131 force lower bounds 95 and 132 at $r=7,8$ | [IteratedBounds](TightPairings/IteratedBounds.lean) | `f7_lower_bound_94`, `f8_lower_bound_131` |
| Length $I_k$ for $k\ge1$, $r\ge6\cdot2^k-3$; worst-case obstruction for restoring the scalar prefix condition | [IteratedBounds](TightPairings/IteratedBounds.lean) | `upper_prepend_step`, `final_prepend_step`, `improved_iterated_lower_bound`, `scalar_extension_worst_case` |
| Record length $<T_r$. One increasing and one decreasing chain give $B+1\le f_{\rm skew}\le2T_r-1$ for $r\ge3$, hence $2r^2+O(r)$; strict separation from unrestricted at $r\ge93$ | [SkewMerged](TightPairings/SkewMerged.lean) | `record_time_bound`, `record_avoiding_bound`, `skew_merged_lower_bound`, `skew_merged_upper_bound`, `beyond_skew_merged` |
| Exact matching deficiency under complete or empty cross edges, two-direction estimate and excluded edge | [MatchingDeficiency](TightPairings/MatchingDeficiency.lean) | `exact_join`, `exact_union`, `interval_two_colors`, `excluded_edge_of_avoiding` |
| Cotree spine; separable threshold at most $\min(4r^2+5r,3r^2+13r+1)$ for $r\ge2$ and at least $B+1$ for $r\ge3$ | [SeparableBounds](TightPairings/SeparableBounds.lean) | `spine_decomposition`, `separable_weighted_upper_bound`, `separable_tail_upper_bound`, `separable_upper_bound`, `separable_lower_bound` |
| Forbidden patterns certify nonseparable length-94 and iterated witnesses | [SeparableBounds](TightPairings/SeparableBounds.lean) | `separable_excludes_2413_3142`, `nonseparable_f7_witness_94`, `nonseparable_iterated_witness` |
| Three increasing chains at $r\ge2$: $[3r,4r+2]$ for either direction, $[4r,4r+2]$ for ascending only | [ChainLadder](TightPairings/ChainLadder.lean) | `three_increasing_chains_lower_bound`, `three_increasing_chains_upper_bound`, `three_increasing_chains_asc_lower_bound`, `three_increasing_chains_asc_forced` |
| Width-eight example, at most $pq+1$ mixed-chain segments, obstruction to three scalar band weights | [ChainLadder](TightPairings/ChainLadder.lean) | `one_layer_example_exact_width`, `mixed_chain_crossing_cuts`, `middle_band_no_scalar_weights` |
| Exposure dichotomy and reduction to $r-1$ on a run with no exposed positions | [PeriodicStructure](TightPairings/PeriodicStructure.lean) | `internal_exposure_dichotomy`, `double_empty_run_reduces` |
| Layered normal form. For $r\ge2$ exclude periods dividing $2r$ or $2r+1$; under uniform drift also divisors of $2r-1$ and $L\le r+2$ | [PeriodicStructure](TightPairings/PeriodicStructure.lean) | `closed_walk_layered_normal_form`, `no_periodic_avoiding_of_divides`, `uniform_drift_good_of_divides_pred`, `uniform_drift_good_of_period_le_add_two`, `negative_drift_good_of_period_le_add_two` |
| Rational lift of overlapping windows; finiteness iff each fixed pair of chain counts has a finite threshold ($r\ge1$) | [ChainLadder](TightPairings/ChainLadder.lean) | `overlap_rational_lift`, `closed_labels_layered`, `extract_avoiding_cycle`, `chain_ladder_finiteness_iff` |

### Python exact computations

| Threshold / $r$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $f(r,2)$ | 6 | 12 | 26 | 44 | 66 | 95 | | |
| $f_{\rm sep}(r,2)$ | 6 | 12 | 26 | 44 | 66 | 94 | | |
| $f_{3,0}(r,2)$ | 6 | 9 | 12 | 15 | 18 | 21 | 24 | 27 |
| $f_{4,0}(r,2)$ | 6 | 10 | 13 | 16 | | | | |
| Periods exhaustively excluded | | | | | | | 5–8 | 5–8 |

At $r=10$ the same search excludes $L=5,6,7,8$, completing the twelve periodic exclusions. Blank cells indicate parameters without a reported result in this table.

### Finding a theorem

All identifiers in the table share the namespace `TightPairings`. For example, the fully qualified window predicate is `TightPairings.IsGoodWindow`. `Cover` defines the recursive matching, `IsAvoidingSeq` quantifies over starts, and `ChainLadder.lean` defines `ChainCover` and `FiniteThreshold`.

### Reproduction

Run from the directory containing `lakefile.toml` with PowerShell, Lean 4.36.0, ripgrep, Python (assertions enabled), and pdfLaTeX with TikZ. Python uses NumPy 2.4.3, Numba 0.68.1 and NetworkX 3.6.1 in the tested environment. Install these with `python -m pip install numpy==2.4.3 numba==0.68.1 networkx==3.6.1` if needed. The source audit succeeds with no matches (rg exit 1). Each printed axiom list must be a subset of `propext`, `Classical.choice`, `Quot.sound`.

~~~powershell
$env:PATH = "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.36.0\bin;$env:PATH"
lake build
if ($LASTEXITCODE) { throw "lake build failed" }
$modules = 'Core','IteratedBounds','PeriodicStructure','SkewMerged','MatchingDeficiency','SeparableBounds','ChainLadder'
foreach ($m in $modules) {
    lake env leanchecker --fresh "TightPairings.$m"
    if ($LASTEXITCODE) { throw "leanchecker failed for $m" }
}
lake env leanchecker --fresh TightPairings
if ($LASTEXITCODE) { throw "leanchecker failed for the root" }
rg --no-ignore -n '\b(sorry|admit|axiom|unsafe|native_decide)\b' -g '*.lean' TightPairings TightPairings.lean
if ($LASTEXITCODE -ne 1) { throw "unexpected source audit result" }
python -B scripts/general_bounds.py
python -B scripts/separable_exact.py 2 3
python -B scripts/three_chain_exact.py 2 3 4
python -B scripts/chain_width_exact.py 3 4
python -B scripts/periodic_exact_exclusion.py --r 8 --period 5
1..2 | ForEach-Object {
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=paper paper/tight_pairings.tex
    if ($LASTEXITCODE) { throw "pdflatex failed" }
}
~~~

For the full unrestricted computations run `python -B scripts/graph.py`, `python -B scripts/dense_graph.py`, and `python -B scripts/sparse_pairing_graph.py --r 7 --audit-edges`. The last run covers hundreds of millions of internal states. Run `separable_exact.py` with arguments `2 3 4 5 6 7`, `three_chain_exact.py` with `2 3 4 5 6 7 8 9`, and `chain_width_exact.py` separately with each pair `2 4`, `3 4`, `4 4`, `5 4`. Run `periodic_exact_exclusion.py` without arguments for all twelve cases. In each case use `python -B scripts/<filename>` followed by the arguments. Scripts whose names include `beam` search a restricted set of candidates and provide witnesses only.

### Formalization and acknowledgments

The author thanks the Lean 4 developers. Mathematical derivation and formalization were AI-assisted. The package uses only Lean 4.36.0 and its bundled `Std`, with zero external package dependencies and zero custom axioms. The 101 public theorems have kernel-checked proofs. Section 7 of the paper reports the separate Python enumerations.

## 中文说明

给定排列，在连续 $2r$ 项中把所有位置分成 $r$ 对。若每对都上升，或每对都下降，就称这个窗口为好窗口。各对可以交错。$f(r,2)$ 是必定出现好窗口的最小长度。对 $r\ge8$，一般有限性仍是公开问题。

下表采用 $e=r\bmod2$、$B=2r^2-3r+3-e$、$I_k=2r^2+(2k-1)r+7-6\cdot2^k-e$ 和 $T_r=2r(2+\lfloor(r-1)/2\rfloor)$。规避长度加一给出阈值下界。可分排列指从单点出发反复拼接两段，每次左段值全高于或全低于右段。

### Lean 已验证结果

| 结果 | 模块 | 定理 |
|---|---|---|
| 窗口配对、两组矩形证书的星形交叠、窗口极差 | [Core](TightPairings/Core.lean) | `cover_iff_pairInvolution`, `dual_chain_star`, `span_bulge` |
| $r\ge3$ 时，符号距离构造的规避长度为 $B$ | [Core](TightPairings/Core.lean) | `general_lower_bound_signed_distance`, `general_lower_bound` |
| 五段中心；七段与九段构造分别在 $r\ge7,8$ 时给出阈值下界 $2r^2-2-e$、$2r^2+r-4-e$ | [IteratedBounds](TightPairings/IteratedBounds.lean) | `five_block_core_avoids`, `seven_block_lower_bound`, `nine_block_lower_bound` |
| $r=7,8$ 的规避长度分别为 94、131，对应下界为 95、132 | [IteratedBounds](TightPairings/IteratedBounds.lean) | `f7_lower_bound_94`, `f8_lower_bound_131` |
| $k\ge1$ 且 $r\ge6\cdot2^k-3$ 时达到长度 $I_k$；给出恢复前缀条件所需的最坏情形约束 | [IteratedBounds](TightPairings/IteratedBounds.lean) | `upper_prepend_step`, `final_prepend_step`, `improved_iterated_lower_bound`, `scalar_extension_worst_case` |
| 逐项取新极值的规避长度小于 $T_r$。一升一降两条链的阈值在 $B+1$ 与 $2T_r-1$ 之间（$r\ge3$），故为 $2r^2+O(r)$；$r\ge93$ 时一般阈值严格更大 | [SkewMerged](TightPairings/SkewMerged.lean) | `record_time_bound`, `record_avoiding_bound`, `skew_merged_lower_bound`, `skew_merged_upper_bound`, `beyond_skew_merged` |
| 跨段边齐全或为空时的匹配缺额递推、双向估计与删边判据 | [MatchingDeficiency](TightPairings/MatchingDeficiency.lean) | `exact_join`, `exact_union`, `interval_two_colors`, `excluded_edge_of_avoiding` |
| 沿分解树得到两翼。$r\ge2$ 时阈值上界为 $\min(4r^2+5r,3r^2+13r+1)$，$r\ge3$ 时下界为 $B+1$ | [SeparableBounds](TightPairings/SeparableBounds.lean) | `spine_decomposition`, `separable_weighted_upper_bound`, `separable_tail_upper_bound`, `separable_upper_bound`, `separable_lower_bound` |
| 禁模式证明长度 94 的见证与迭代见证可取为非可分排列 | [SeparableBounds](TightPairings/SeparableBounds.lean) | `separable_excludes_2413_3142`, `nonseparable_f7_witness_94`, `nonseparable_iterated_witness` |
| 三条递增链且 $r\ge2$ 时，允许两个方向的阈值在 $[3r,4r+2]$，仅允许上升时在 $[4r,4r+2]$ | [ChainLadder](TightPairings/ChainLadder.lean) | `three_increasing_chains_lower_bound`, `three_increasing_chains_upper_bound`, `three_increasing_chains_asc_lower_bound`, `three_increasing_chains_asc_forced` |
| 宽度恰为八的例子、混合链至多分为 $pq+1$ 段、三值带的标量权重障碍 | [ChainLadder](TightPairings/ChainLadder.lean) | `one_layer_example_exact_width`, `mixed_chain_crossing_cuts`, `middle_band_no_scalar_weights` |
| 暴露位置的二分性质，以及连续双空切片向 $r-1$ 的降阶 | [PeriodicStructure](TightPairings/PeriodicStructure.lean) | `internal_exposure_dichotomy`, `double_empty_run_reduces` |
| 局部周期比较有分层漂移正规形。$r\ge2$ 时排除整除 $2r$ 或 $2r+1$ 的周期；漂移同向时还排除整除 $2r-1$ 的周期及 $L\le r+2$ | [PeriodicStructure](TightPairings/PeriodicStructure.lean) | `closed_walk_layered_normal_form`, `no_periodic_avoiding_of_divides`, `uniform_drift_good_of_divides_pred`, `uniform_drift_good_of_period_le_add_two`, `negative_drift_good_of_period_le_add_two` |
| 重叠窗口可由同一有理数序列实现。对固定 $r\ge1$，一般有限性等价于每一组固定链数都有有限阈值 | [ChainLadder](TightPairings/ChainLadder.lean) | `overlap_rational_lift`, `closed_labels_layered`, `extract_avoiding_cycle`, `chain_ladder_finiteness_iff` |

### Python 穷举结果

| 阈值 / $r$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $f(r,2)$ | 6 | 12 | 26 | 44 | 66 | 95 | | |
| $f_{\rm sep}(r,2)$ | 6 | 12 | 26 | 44 | 66 | 94 | | |
| $f_{3,0}(r,2)$ | 6 | 9 | 12 | 15 | 18 | 21 | 24 | 27 |
| $f_{4,0}(r,2)$ | 6 | 10 | 13 | 16 | | | | |
| 周期穷举排除 | | | | | | | 5–8 | 5–8 |

周期穷举还在 $r=10$ 时排除了 $L=5,6,7,8$，合计 12 组参数。空格表示本表未给出精确值。

特别地，$f(7,2)=95$，可分排列的阈值为 94。一般阈值的下界 95 另有 Lean 证明，上界 95 来自有限图枚举。

### 复现

在含有 `lakefile.toml` 的目录打开 PowerShell，依次执行上方 [Reproduction](#reproduction) 命令块。`lake build` 构建证明库并显示公理依赖。`leanchecker --fresh` 用新的检查环境复核编译结果。`rg` 扫描证明源码，预期退出码为 1，匹配数为零。五条 Python 命令分别检查构造、可分排列、三链、四链与周期排除。最后两轮 `pdflatex` 解析引文与交叉引用。完整枚举的脚本和参数列于同一节，$r=7$ 的一般图计算涉及数亿个状态。

感谢 Lean 4 开发者。数学推导与形式化使用了 AI 辅助。Lean 库仅依赖随 Lean 4.36.0 提供的 `Std`，自定义公理为零。
