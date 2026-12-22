# A pure test for every mixed pair

[Density.lean](RankTest/Density.lean) proves the sufficient direction of Theorem 1 in [the paper](../paper.pdf). The endpoint is `PolarTest.density_sufficient`. Take a complex Hilbert space of dimension $d$ and a finite family of observables specified by orthonormal eigenbases, real eigenvalues, real coefficients and positive real exponents. If

$$
t\ \geq\ \max\{\min(s,d-1),\,\min(2s,\lfloor d/2\rfloor)\},
$$

then nonnegativity of the centred cost for all unit-vector pairs at level $t$ implies nonnegativity for every pair of density operators at level $s$. The theorem allows coefficients of either sign. The positive sums of the paper are a special case.

Version 5.0 is dated 20 December 2026. The [v4.0 archive](https://github.com/GhoulRabbit/mixed-quantum-transport-tests/tree/v4.0) preserves the manuscript and the original 24 lemmas. The current [audit](verification.txt) covers 208 declarations in 36 proof modules. Astra, an AI assistant from OpenAI, wrote and checked the additional formal proofs.

## The pure-state test in Hilbert–Schmidt coordinates

At level $s$ the space consists of $s$ copies of the physical space. A joint vector is an operator $X$. We work in the Hilbert–Schmidt coordinates of Section 1. Each observable contributes

$$
c_a \sum_{i,j}|r_{ai}-r_{aj}|^{p_a}
   |\langle b_{ai},X b_{aj}\rangle|^2 .
$$

Here the indices include the copy, and each eigenvalue is repeated across the copies. The definition [spectralEnergy](RankTest/Expansion.lean) also accepts an arbitrary symmetric real table with zero diagonal in place of the power kernel.

A plan is a finite family of operators $X_i$ with $\sum_i X_i X_i^*=R$ and $\sum_i X_i^*X_i=S$. We use $R=\sigma$ and $S=\rho$ in the paper's order of marginals, with the conjugation on the second space absorbed by the coordinates. Probabilities are included in the squared lengths of the vectors. The cost is the real infimum of $\sum_i E(X_i)$ over all such families. Centring subtracts half of each self-cost. The predicates `PureFor` and `MixedFor` use this same infimum.

The interface with the tensor formulation uses the usual finite-dimensional identification of joint vectors with operators and the spectral decomposition of a positive joint state into a finite ensemble. These identifications and attainment of the minimum are outside the formal statement. [Transport](RankTest/Transport.lean) proves the result for every pair admitting a plan. [Density](RankTest/Density.lean) treats all positive semidefinite Hermitian operators of trace one. It constructs a plan by taking all pairs of columns of two spectral decompositions, so the final theorem has no feasibility or optimizer hypothesis.

## Structure of the proof

1. [Spectral](RankTest/Spectral.lean), [Cuts](RankTest/Cuts.lean) and [Expansion](RankTest/Expansion.lean) reduce the spectral energy to a signed sum of squared commutators. For each ordered pair of indices use their two indicator functions and the sum of the indicators. The cross term recovers the off-diagonal entry. This identity holds at every auxiliary multiplicity with the same physical operators and weights.
2. [Support](RankTest/Support.lean) and [PureCost](RankTest/PureCost.lean) show that all operators in a plan for a pure pair are proportional to the product vector. The cost of the product gives the one-column test. [Decompose](RankTest/Decompose.lean) and [Auxiliary](RankTest/Auxiliary.lean) identify that test with nonnegativity on traceless Hermitian matrices whose positive and negative indices are both at most $t$.
3. [Cutoff](RankTest/Cutoff.lean) proves the polar inequality on the target space. At $t\geq 2s$, [Doubling](RankTest/Doubling.lean) uses two copies and polarization. At $t\geq\lfloor d/2\rfloor$, [Inertia](RankTest/Inertia.lean) and [Pencil](RankTest/Pencil.lean) rule out a negative plane by a path from $X$ to $-X$. [Measurements](RankTest/Measurements.lean) and [Witness](RankTest/Witness.lean) reduce the remaining obstruction to one linear constraint. The first term of the threshold supplies the one-column test at the target level.
4. [Factor](RankTest/Factor.lean), [Products](RankTest/Products.lean) and [Energy](RankTest/Energy.lean) replace each joint vector $X$ by two trial self-couplings $P,Q$. The polar inequality gives $E(P)+E(Q)\leq 2E(X)$. Adding over a plan preserves its two marginals separately. Hence the sum of the two self-costs is at most twice the value of **every** trial plan. [Lower](RankTest/Lower.lean) supplies a common lower bound for signed costs, and [Plans](RankTest/Plans.lean) takes the infimum. This argument avoids a separate proof of optimality for the trial self-couplings.

## Other conclusions and limits

[Phase](RankTest/Phase.lean) proves that any negative common-Gram polar test in dimension $d\geq2$ has a negative witness with at most $d-1$ columns. It uses either a common kernel vector or a direction in which the two maps agree up to phase. Converting a negative polar witness to a pair with negative **centred** cost also uses the self-coupling result in the paper.

The necessity of the auxiliary threshold, the full variational identity, and the sharp examples for the rank thresholds remain arguments in the paper. The earlier files below check selected steps of those examples.

## Rebuild

With Lean 4.19.0 and Python 3.10 or later, run the following commands in this directory. The Mathlib commit is pinned in lakefile.toml.

```text
lake update
lake exe cache get
lake env python verify.py
```

The verifier rebuilds in a temporary directory with warnings as errors and prints the axiom dependencies of each declaration. [verification.txt](verification.txt) records the successful build. An existing installation of the same mathlib commit and toolchain can also supply the dependency paths via LEAN_PATH.

## Quantitative results in version 5

The following checks in the RankWindow namespace address the new estimates in Sections 5–9.

* [TwoRanges](RankTest/TwoRanges.lean) checks the exterior-product identity after expanding pairings into real and imaginary parts, the two-variable trace inequality and the normalization algebra. It assumes the trace and sector data in the text.
* [Removal](RankTest/Removal.lean) proves the scalar rank-removal inequalities, the telescoping step and the finite-sum absorption bounds. The stationary inequality from the minimizing pair is an input.
* [Window](RankTest/Window.lean) selects a pair under two finite budgets, proves the polynomial inequality for the last step and handles the longer windows after the subspace estimates.
* [LocalJet](RankTest/LocalJet.lean) checks the exact rank-two implications of the three displayed scalar minors. The approximations and passage to small errors use the text.
* [MomentLimit](RankTest/MomentLimit.lean) bounds individual defects by total moment errors, and checks the whitening trace and final scalar separation inequalities.
* [Replica](RankTest/Replica.lean) proves the joint integer rank budget, the trace absorption inequality, normalization of the trial and the scalar coefficient of the finite fourth-moment construction.

## Earlier checks of the shift and the version 4 interpolation proof

* [ShiftBound](RankTest/ShiftBound.lean) verifies equations (22)–(23) in scalar coordinates. The first row direction is the first basis vector, x is the corresponding diagonal of the remaining Gram matrix, d lists the other diagonal entries, and y is the squared norm of its off-diagonal entries. The program verifies the algebraic bound, sharpness and strict decrease. Factoring a matrix, choosing the basis, and realizing the equality cases in n rows are proved on paper.

* [Projection](RankTest/Projection.lean) uses the real weights in (33). The list of scalar overlaps may have zeros at the exceptional indices. With the two moment identities at a node, no_lost_index proves that all entries are nonzero. complex_concentration gives (35) for an arbitrary complex overlap. diagonal_recovery proves the equality case for the last two norm sums.
* [Rigidity](RankTest/Rigidity.lean) proves that a finite list of Hermitian matrices whose trace squares sum to zero vanishes term by term. recover_node uses this result with the block norm identities. gram_dimension uses injectivity of the target Gram matrix to infer injectivity of the map to the column space. strict_rank_obstruction proves the contradiction once the normalized moment comparisons hold for all pairs of coordinates.
* [Nodes](RankTest/Nodes.lean) combines these arguments. In node_moments_impossible, J and K index the active and inactive terms respectively. Y is the list of active coefficient matrices with one vector per row. G is the Gram matrix of the rescaled target. Its size is r and each Y has m columns, with m < r. The inactive blocks are D. The weights w are positive and have sum of squares one. The target diagonal entries s are positive. The lists x are the corresponding active squared norms.
* CoordinateTest allows the old diagonal condition or the measurements at a new node. For the latter, T is the inactive cross block at the normalized derivative. It is assumed Hermitian with total trace square zero. Two squared norm comparisons include the contributions of T and D. The remaining two identities hm and hn are the mixed traces for the blocks (aa,ba) and (aa,bb). The argument first determines x and the inactive diagonals. It then recovers every Gram entry and derives the dimension contradiction.

The polynomial factorization, positivity of the four-level seed, extraction of limits, extraction of the finite hypotheses from those limits, and realization of the sharpness examples by positive sums of observable costs are outside the Lean files. The integer verification of the certificate is in [four.py](../four.py).
