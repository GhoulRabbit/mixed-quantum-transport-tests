# Sharp pure-state tests for mixed quantum transport costs

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2.0 · 18 December 2026

[Paper page](https://ghoulrabbit.github.io/mixed-quantum-transport-tests/) · [PDF](paper.pdf) · [TeX](paper.tex) · [Citation file](CITATION.cff)

## How large must the auxiliary system be for pure states to detect negative centred quantum transport costs on mixed states?

For finite sums of observable costs, the least pure-test auxiliary dimension detecting all mixed failures at level s in dimension d is max{min(s,d−1), min(2s,⌊d/2⌋)}. A rank-two pair already requires the full increase whenever this value exceeds s. The paper derives the canonical self-cost from pure positivity, gives a polar formula for rank-constrained minima and constructs an exact marginal-rank hierarchy. An integer certificate proves that in dimension four, rank two can miss a failure at rank three.

This addresses the noncommuting sign problem in [discussion item 2 of Quantum transport cost cones](https://www.evidencepress.org/releases/quantum-transport-cost-cones/). Theorem 1 gives the dimension threshold. Theorems 2 and 4 give the rank results and variational test. Theorem 9 and the appendix settle dimension four. The optimal unassisted rank threshold in dimensions d ≥ 5 is between d−2 and d−1.

## 非交换可观测量的量子输运代价之和何时对混合态非负？纯态检测需要多大的辅助系统？

物理维数为 d，待检混态带 s 维辅助系统。检出所有负值所需的最小纯态辅助维数恰为 max{min(s,d−1), min(2s,⌊d/2⌋)}。需要增加辅助维数时，一对秩二混态就能迫使检验达到这个门槛。无辅助系统时，三维只验纯态就够了，四维则可能直到两边都达到秩三才首次出现负值。附录给出四维例子的整数证书。五维及以上的通用秩门槛落在 d−2 与 d−1 之间。

## Verification

The integer certificate in four.py uses the Python standard library. It checks the Schur complement, the real restriction, and all 13,375 accepted boxes by exact Bernstein subdivision. The other two programs use NumPy to test the polynomial reduction, the interpolation nodes and the transport identities. Numerical examples are independent checks. The general statements are proved in the paper.

```text
python four.py
python crosscheck.py
python check_transport.py
xelatex paper.tex
xelatex paper.tex
xelatex paper.tex
```

[Recorded results](checks.txt). Use Python 3.10 or later with assertions enabled. The TeX source uses Times New Roman and TeX Gyre Termes Math.

Astra developed the arguments and examples, wrote the manuscript and the verification programs, and ran the checks. The acknowledgment in the paper details the AI contribution.

## Versions and citation

Zirun Nie. Sharp pure-state tests for mixed quantum transport costs. Preprint, version 2.0, 18 December 2026. https://github.com/GhoulRabbit/mixed-quantum-transport-tests/tree/v2.0

[Version 1.0, 6 December 2026](https://github.com/GhoulRabbit/mixed-quantum-transport-tests/tree/6637f588162416460b96e8e3834b8e4dc8273357) contains the uniform factor two, its sharpness in dimension 12s, and the dual criterion. [Version 2.0](https://github.com/GhoulRabbit/mixed-quantum-transport-tests/tree/v2.0) determines the threshold for each d and s, proves the canonical self-coupling criterion, and adds the rank constructions and the four-dimensional certificate.
