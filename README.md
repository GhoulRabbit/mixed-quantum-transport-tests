# Sharp pure-state tests for mixed quantum transport costs

Zirun Nie · Qiuzhen College, Tsinghua University · Version 5.0 · 20 December 2026

[Paper page](https://ghoulrabbit.github.io/mixed-quantum-transport-tests/) · [Full PDF](paper.pdf) · [TeX source](paper.tex) · [Citation file](CITATION.cff)

## Errors undetected by low-rank tests

How much error can low-rank tests miss in centred quantum transport?

In dimension d, test nonnegativity on all pairs of marginal ranks at most k. Suppose the cost is a finite positive sum of observable costs at a fixed exponent p > 2 and has operator norm one. The worst missed loss on unrestricted pairs vanishes as d grows exactly when k/d tends to one. For d ≥ 9, checking up to rank d−2 leaves a worst error at most 2π²/(d²(d−4)) and at least an inverse power of d. Its exact asymptotic order is open.

The proof bounds the cost of deleting a direction in a short spectral arc. For the lower bound, a trace coordinate permits the same small-dimensional obstruction to be repeated, with the negative gap surviving normalization. The result includes restricted failing ranks j through R = min(j,d−1).

## Ancilla dimensions for pure-state tests

How large an ancilla lets pure states detect failure on mixed states?

At physical dimension d and target auxiliary dimension s, the least auxiliary dimension for pure tests is max{min(s,d−1), min(2s,⌊d/2⌋)}. If the minimum exceeds s, a pair of rank-two states can already force the increase. Without an ancilla, the sharp universal rank threshold is one in dimensions two and three, and d−1 in every dimension d ≥ 4.

The starting question is [research direction 2 in *Quantum transport cost cones*](https://www.evidencepress.org/releases/quantum-transport-cost-cones/). Theorem 5 gives the variational criterion using pairs of maps with the same Gram matrix.

## 低秩检验对中心化量子输运代价的误差

非交换可观测量的量子输运代价之和何时对混合态非负？只验低秩态会漏掉多大的负值？

在物理维数 d、辅助维数 s 下，纯态检验所需的最小辅助维数为 max{min(s,d−1), min(2s,⌊d/2⌋)}。撤去辅助系统后，二、三维只需检查纯态。从四维起，精确的通用秩门槛为 d−1。固定 p > 2，把代价算子范数归一化后，如果只检查秩至多为 k 的态对，遗漏的最大负值幅度随维数增长趋于零，当且仅当 k/d 趋于 1。只少检查最后一层时，误差上界为三次倒数阶。下界为某个逆多项式，最优幂次仍然未知。

## Main results

[Thresholds and exact rank profile](paper.pdf#page=2) · [Bounds for the worst loss](paper.pdf#page=3) · [Variational identity](paper.pdf#page=6) · [Rank deletion and the cubic estimate](paper.pdf#page=14) · [Polynomial separation](paper.pdf#page=21) · [Recovery at each node](paper.pdf#page=24) · [Rank of the failing pair](paper.pdf#page=29) · [Open questions and scope of formal verification](paper.pdf#page=32) · [Integer certificate](paper.pdf#page=36)

## Verification

The standard-library verifier [four.py](four.py) checks the four-level integer certificate, including 13,375 accepted Bernstein boxes. The NumPy programs check polynomial identities, transport calculations and boundary cases. [window_checks.py](window_checks.py) compares operator spectra, local rank tests and tensor normalizations on finite examples.

Lean proves the sufficient direction of Theorem 1 for the finite spectral model, including the infimum over couplings. The audit covers 208 statements in 36 proof modules. New checks cover scalar estimates for rank deletion, spectral window selection, the local minors, moment stability and the dimension budget for repetition. The rank theorems have partial verification. The full interpolation, separation and realization proofs are in the text.

[Formal proof guide](lean/README.md) · [Sufficient direction](lean/RankTest/Density.lean) · [Audit](lean/verification.txt) · [Integer and numerical results](checks.txt)

```text
python four.py
python crosscheck.py
python nodes.py
python check_transport.py
python checkshift.py
python window_checks.py
xelatex paper.tex
xelatex paper.tex
xelatex paper.tex
```

Use Python 3.11 or later with assertions enabled. The recorded numerical output uses Python 3.12.14, NumPy 2.3.5 and one OpenBLAS thread (OPENBLAS_NUM_THREADS=1). The last digits can depend on the numerical libraries. The TeX source uses Times New Roman and TeX Gyre Termes Math.

Astra, an AI assistant from OpenAI, developed the proofs and examples, wrote the manuscript and verification programs, and ran the checks. Section 1 and the acknowledgment describe the division of work.

## Versions and citation

Zirun Nie. Sharp pure-state tests for mixed quantum transport costs. Preprint, version 5.0, 20 December 2026. https://github.com/GhoulRabbit/mixed-quantum-transport-tests/tree/v5.0

PDF SHA-256 for [v5.0](https://github.com/GhoulRabbit/mixed-quantum-transport-tests/tree/v5.0) is 04b1be8225d00a02b167871a74253cb06feb3e9c7e582bcc0a12a45ce9ea409e.

[Version 1.0, 6 December 2026](https://github.com/GhoulRabbit/mixed-quantum-transport-tests/tree/6637f588162416460b96e8e3834b8e4dc8273357) contains the uniform factor two, its sharpness in dimension 12s, and the dual criterion. [Version 2.0](https://github.com/GhoulRabbit/mixed-quantum-transport-tests/tree/v2.0) determines the threshold for each d and s, proves the canonical self-coupling criterion, and adds the rank constructions and the four-dimensional certificate. [Version 3.0](https://github.com/GhoulRabbit/mixed-quantum-transport-tests/tree/v3.0) resolves the last marginal-rank question in every dimension and adds a partial Lean verification.

[Version 4.0](https://github.com/GhoulRabbit/mixed-quantum-transport-tests/tree/v4.0) adds the sharp coefficient, the scalar Lean proof and the shift comparisons.

The [19 December supplement](https://github.com/GhoulRabbit/mixed-quantum-transport-tests/tree/ba8d5b06e5149debb535131b098ed647c3f1675c) proves the sufficient auxiliary bound in Lean. Version 5.0 adds the normalized profile, quantitative upper and lower bounds, a trace-augmented separation proof, and 30 further formal checks. The earlier archives retain their own texts and proof files.
