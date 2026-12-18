# Sharp pure-state tests for mixed quantum transport costs

Zirun Nie · Qiuzhen College, Tsinghua University · Version 4.0 · 18 December 2026

[Paper page](https://ghoulrabbit.github.io/mixed-quantum-transport-tests/) · [PDF](paper.pdf) · [TeX](paper.tex) · [Citation file](CITATION.cff)

## How large must the auxiliary system be for pure states to detect negative centred quantum transport costs on mixed states?

For sums of observable costs, the smallest pure-test auxiliary dimension covering mixed pairs at level s is max{min(s,d−1), min(2s,⌊d/2⌋)}. Whenever the minimum exceeds s, two rank-two states already force the increase. Without an auxiliary system, what is the first marginal rank at which the centred cost can be negative? Pure states suffice for d = 2, 3. In every dimension d ≥ 4 the sharp universal rank threshold is d−1, even at a fixed exponent p > 2. The proof combines an integer certificate in dimension four with interpolation at real nodes. A derivative at each node controls matrix blocks lost on restriction.

This addresses the noncommuting sign problem in [discussion item 2 of Quantum transport cost cones](https://www.evidencepress.org/releases/quantum-transport-cost-cones/). Theorem 1 gives the dimension threshold. Theorems 2 and 4 give the rank results and variational test. Theorem 9 and the appendix settle dimension four. Theorem 11 proves sharpness in every higher dimension via second moments and derivatives at interpolation nodes.

## 非交换可观测量的量子输运代价之和何时对混合态非负？纯态检测需要多大的辅助系统？

给定物理维数 d，混态带 s 维辅助系统，纯态检验所需的最小辅助维数恰为 max{min(s,d−1), min(2s,⌊d/2⌋)}。需要增维时，一对秩二混态就能迫使检验达到这个门槛。完全去掉辅助系统后，二、三维只验纯态即可。从四维起，通用秩门槛恰为 d−1。存在这样的代价，只要任一边的秩小于 d−1 就始终非负，两个边缘态的秩同时达到 d−1 时才出现负值。四维的整数证书配合多项式插值给出所有高维反例。

## Verification

The integer certificate in four.py uses the Python standard library. It checks the Schur complement, the real restriction, and all 13,375 accepted boxes by exact Bernstein subdivision. NumPy checks the polynomial reduction, transport identities and higher-dimensional boundary examples.

A Lean supplement dated 19 December 2026 proves the sufficient direction of Theorem 1 in spectral coordinates. At every auxiliary dimension meeting the bound, the pure tests imply the centred inequality for all pairs of density operators. The proof replaces each trial plan by two self-couplings and then takes an infimum. See [density_sufficient](lean/RankTest/Density.lean) and the [proof guide](lean/README.md).

The 30 modules also check the polar reduction to d−1 columns and selected steps in Sections 6 and 8. The dictionary between tensor states and operator ensembles, the necessity of the threshold and the full sharpness arguments are given in the paper. The supplement leaves the v4.0 manuscript and archive unchanged.

```text
python four.py
python crosscheck.py
python check_transport.py
python nodes.py
python checkshift.py
xelatex paper.tex
xelatex paper.tex
xelatex paper.tex
```

[Recorded results](checks.txt) · [Lean scope and rebuild](lean/README.md) · [Lean audit](lean/verification.txt). Use Python 3.10 or later with assertions enabled. The recorded floating-point residuals use Python 3.12.14, NumPy 2.3.5 and one OpenBLAS thread (`OPENBLAS_NUM_THREADS=1`). The last digits can vary with the numerical libraries. The TeX source uses Times New Roman and TeX Gyre Termes Math.

Astra developed the arguments and examples, wrote the manuscript and the verification programs, and ran the checks. The acknowledgment in the paper details the AI contribution.

## Versions and citation

Zirun Nie. Sharp pure-state tests for mixed quantum transport costs. Preprint, version 4.0, 18 December 2026. https://github.com/GhoulRabbit/mixed-quantum-transport-tests/tree/v4.0

[Version 1.0, 6 December 2026](https://github.com/GhoulRabbit/mixed-quantum-transport-tests/tree/6637f588162416460b96e8e3834b8e4dc8273357) contains the uniform factor two, its sharpness in dimension 12s, and the dual criterion. [Version 2.0](https://github.com/GhoulRabbit/mixed-quantum-transport-tests/tree/v2.0) determines the threshold for each d and s, proves the canonical self-coupling criterion, and adds the rank constructions and the four-dimensional certificate. [Version 3.0](https://github.com/GhoulRabbit/mixed-quantum-transport-tests/tree/v3.0) resolves the last marginal-rank question in every dimension and adds a partial Lean verification.

[Version 4.0](https://github.com/GhoulRabbit/mixed-quantum-transport-tests/tree/v4.0) adds the sharp coefficient, the scalar Lean proof and the shift comparisons.
