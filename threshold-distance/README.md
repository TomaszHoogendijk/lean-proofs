# Positive distance eigenvalues of threshold graphs

**Yes.** For every $n\ge 1$, the maximum of $i_+(D(G))$ over connected threshold graphs of order $n$ is exactly

$$\boxed{\left\lfloor\frac{n+4}{6}\right\rfloor}.$$

This answers [Problem 8.4 of Dionatan R. Schmidt and Fernando C. Tura](https://arxiv.org/html/2612.02794#S8.Thmtheorem4), *The inertia of the distance matrix of threshold graphs*, arXiv:2612.02794v1.

**Prior work.** The upper bound was already proved in
[trureturing #39111](https://github.com/the-omega-institute/trureturing/pull/39111),
merged on 3 December 2026, and in
[Zixuan He's preprint of 5 December](https://worldresearchstate.com/research/papers/WRS-P003830/v/1/).
Attainment at every order follows from that bound, Schmidt and Tura's Example 6.9(b)
and Lemma 7.1, with the small orders handled separately. This project proves
attainment in Lean. As far as I know, the short prefix-sum proof below is new, and so
is its extension to real symmetric zero-diagonal matrices with each column constant
above the diagonal in some ordering, with constants in $[1,2]$
([`Prefix.upper`](ThresholdDistance/Prefix.lean)).

**No results from the paper are assumed.** There are two Lean proofs of the upper bound. The short proof below works directly with prefix sums. The [signature proof](SIGNATURE.md) establishes the positive-index identity in [equation (6.4)](https://arxiv.org/html/2612.02794#S6.E4) and handles all pivots exactly. The reduction proved here concerns the positive index at $\lambda=0$.

## What Lean proves

All names below are in the namespace `ThresholdDistance`. The graph is a Mathlib `SimpleGraph` on a finite vertex type. The entry at $(u,v)$ of `distanceMatrix G` is the natural number `G.dist u v` cast to the reals. The index counts the strictly positive entries in `Matrix.IsHermitian.eigenvalues`, with multiplicity.

| Lean result | Statement |
|---|---|
| [`problem_8_4_explicit`](ThresholdDistance.lean) | The entire question stated using only Mathlib definitions, with the creation-order condition and eigenvalue count expanded |
| [`problem_8_4`](ThresholdDistance/Graph.lean) | The floor bound for every connected threshold graph, including the singleton |
| [`maximum`, `sharp`](ThresholdDistance/Sharpness.lean) | The exact maximum and an attaining graph on `Fin n` for every $n\ge1$ |
| [`Prefix.upper`](ThresholdDistance/Prefix.lean) | The same bound for any real symmetric zero-diagonal matrix with each column constant above the diagonal in some ordering, with all constants in $[1,2]$ |
| [`Pivots.bound`](ThresholdDistance/Pivots.lean) | The arithmetic inequality for integer lists with rational pivots |
| [`tridiagonal_count`, `tridiagonal_bound`](ThresholdDistance/Tridiagonal.lean) | Exact agreement with the eigenvalue count, and the bound for the tridiagonal matrix |
| [`Signature.Realizes.reduction`, `Signature.Realizes.exact_count`](ThresholdDistance/Reduction.lean) | $i_+(D)+(h-1)=i_+(S_0)$ and the corresponding rational counting formula |
| [`signature_iff`, `problem_8_4_via_signature`](ThresholdDistance/Runs.lean) | Equivalence of the two graph descriptions and the second proof for the paper's range $n\ge2$ |

## Direct proof

Number the vertices in creation order, starting at 1. Each new vertex is adjacent to all or none of its predecessors. For $n\ge2$, connectedness forces the last vertex to dominate. Hence for $i<j$ the distance $D_{ij}$ equals $c_j=1$ if vertex $j$ was dominating and $c_j=2$ otherwise. In the latter case the last vertex is a common neighbor. Set $c_1=2$.

Let $p_0=0$ and $p_i=x_1+\cdots+x_i$. Expanding above the diagonal gives

$$\tfrac12 x^T D x=\sum_{i=0}^{n-1} c_{i+1}p_i(p_{i+1}-p_i).$$

Impose $p_i=0$ at the positive multiples of six up to $n-1$ and at $n-1$ itself. After omitting repetitions and $p_0$, this takes $\lceil(n-1)/6\rceil=\lfloor(n+4)/6\rfloor$ linear equations.

Use the periodic weights

$$(w_0,w_1,w_2,w_3,w_4,w_5)=(0,0,1/2,2/3,3/4,1),\qquad w_{i+6}=w_i.$$

For $0\le i<n-1$, put $u=p_i$, $v=p_{i+1}$ and $c=c_{i+1}$. We claim

$$w_i u^2 + c u(v-u)\le w_{i+1}v^2.$$

For residue 0 we have $u=0$, and for residue 5 we have $v=0$. For the other four residues $c-w_i>0$, so completing the square reduces the claim to $4(c-w_i)w_{i+1}-c^2\ge0$. At the two possible values of $c$ the differences are

| $i\bmod 6$ | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| $c=1$ | 1 | $1/3$ | 0 | 0 |
| $c=2$ | 0 | 0 | 0 | 1 |

The original inequality is affine in $c$, so it holds on the whole interval $[1,2]$.

Summation telescopes to zero because $p_0=p_{n-1}=0$. The last summand of the distance form vanishes separately. Thus $x^T D x\le0$ on the common kernel of the equations.

The span of the positive eigenvectors is strictly positive away from zero. Restricting the map of prefix sums to this span gives an injection into a space with one coordinate per equation. This proves the claimed bound. [Inertia.lean](ThresholdDistance/Inertia.lean) formalizes this dimension argument using Mathlib's spectral theorem.

## Sharpness

For $n\ge8$ write $n=6k+2+r$ with $k\ge1$ and $0\le r<6$. Use the creation sequence

$$(0^3 1^3)^{k-1}0^3 1^{5+r}.$$

At $r=0$ this is [Example 6.9(b)](https://arxiv.org/html/2612.02794#S6.Thmtheorem9). Its dual diagonal starts with 1, has interior entries 3, and ends with $3+r$. The pivots are 1 up to the last, which is $1+r$. Thus $i_+(S_0)=2k$, and the proved identity gives $i_+(D)=k+1=\lfloor(n+4)/6\rfloor$. For $2\le n\le7$, the complete graph attains 1. The singleton attains 0.

## Reproduce

From this directory, with Lean and Lake available through elan, run

```sh
lake exe cache get
lake build
lake env lean ThresholdDistance.lean
```

[The root file](ThresholdDistance.lean) prints the dependencies of the results. Only `propext`, `Classical.choice` and `Quot.sound` occur. To replay the project declarations with the kernel, run `lake env leanchecker -v ThresholdDistance`.

The project pins Lean 4.34.1 in [lean-toolchain](lean-toolchain) and Mathlib revision [d13f23b](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612) in [lake-manifest.json](lake-manifest.json). [JOURNAL.md](JOURNAL.md) records the development and corrections.

## Who did what

Tomasz Hoogendijk chose this problem from an AI-generated shortlist, directed the
project and decided to publish the result. Claude (Anthropic) proposed the target
while scouting, with a computer check up to 160 vertices and a proof sketch for the
tridiagonal route. OpenAI Codex found and repaired gaps in that sketch, found the
shorter prefix-sum proof itself, and wrote the Lean code and this text. Claude then
checked the statement against the paper and rebuilt the package independently.
