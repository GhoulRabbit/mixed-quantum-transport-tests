# Checks of Sections 6 and 8

The first three modules check 14 finite algebraic statements used in the proof of Theorem 11. The fourth checks 10 scalar lemmas used in Section 6. They include the equality cases for complex second moments, the disappearance of inactive Hermitian blocks, and the contradiction with the dimension of the Gram factor. The full argument, including the analytic steps, is in the [paper](../paper.pdf).

## Rebuild

With Lean 4.19.0 and Python 3.10 or later, run the following commands in this directory. The Mathlib commit is pinned in lakefile.toml.

```text
lake update
lake exe cache get
lake env python verify.py
```

The verifier rebuilds in a temporary directory with warnings as errors and prints the axiom dependencies of each declaration. [verification.txt](verification.txt) records the successful build. An existing installation of the same mathlib commit and toolchain can also supply the dependency paths via LEAN_PATH.

## Correspondence with the proof

* [ShiftBound](RankTest/ShiftBound.lean) verifies equations (22)–(23) in scalar coordinates. The first row direction is the first basis vector, x is the corresponding diagonal of the remaining Gram matrix, d lists the other diagonal entries, and y is the squared norm of its off-diagonal entries. The program verifies the algebraic bound, sharpness and strict decrease. Factoring a matrix, choosing the basis, and realizing the equality cases in n rows are proved on paper.

* [Projection](RankTest/Projection.lean) uses the real weights in (33). The list of scalar overlaps may have zeros at the exceptional indices. With the two moment identities at a node, no_lost_index proves that all entries are nonzero. complex_concentration gives (35) for an arbitrary complex overlap. diagonal_recovery proves the equality case for the last two norm sums.
* [Rigidity](RankTest/Rigidity.lean) proves that a finite list of Hermitian matrices whose trace squares sum to zero vanishes term by term. recover_node uses this result with the block norm identities. gram_dimension uses injectivity of the target Gram matrix to infer injectivity of the map to the column space. strict_rank_obstruction proves the contradiction once the normalized moment comparisons hold for all pairs of coordinates.
* [Nodes](RankTest/Nodes.lean) combines these arguments. In node_moments_impossible, J and K index the active and inactive terms respectively. Y is the list of active coefficient matrices with one vector per row. G is the Gram matrix of the rescaled target. Its size is r and each Y has m columns, with m < r. The inactive blocks are D. The weights w are positive and have sum of squares one. The target diagonal entries s are positive. The lists x are the corresponding active squared norms.
* CoordinateTest allows the old diagonal condition or the measurements at a new node. For the latter, T is the inactive cross block at the normalized derivative. It is assumed Hermitian with total trace square zero. Two squared norm comparisons include the contributions of T and D. The remaining two identities hm and hn are the mixed traces for the blocks (aa,ba) and (aa,bb). The argument first determines x and the inactive diagonals. It then recovers every Gram entry and derives the dimension contradiction.

The polynomial factorization, positivity of the four-level seed, extraction of limits, analytic estimate (36), extraction of the finite hypotheses from those limits, and realization by observable costs are outside the Lean files. The integer verification of the certificate is in [four.py](../four.py).