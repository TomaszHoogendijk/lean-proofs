# Pressing sequences over the three-element field

**Yes. Every finite forest is edge indifferent over $\mathbb F_3$.** This answers
[Question 1 of Cooper, Liming and Whitlatch](https://arxiv.org/pdf/2612.12450v1#page=10).
The package also formalizes the converse, which the paper already proves as
Proposition 4: if a graph contains a cycle, changing the sign of just one edge on
that cycle can change which pressing orders succeed. Together they give the
characterization asked about in the paper: a finite graph is edge indifferent over
$\mathbb F_3$ exactly when it is acyclic.

**Prior work.** [Scott Schubr](https://doi.org/10.5281/zenodo.25029164) gave the
switching argument and a fuller classification on 9 December 2026.
[Zixuan He's Theorem 1](https://worldresearchstate.com/research/papers/WRS-P008053/v/1/)
covers forests and is dated 12 December.
[Matthew Eucaristo's Lean proof](https://github.com/Matthew-Eucaristo/f3-forest-edge-indifference/commit/98ad9a27b87ff3a4395154af5b0c5c095691c0ac)
is dated 14 December. This package is an independent Lean proof.

Both results are in [PressingSequences.lean](PressingSequences.lean).

```lean
theorem acyclic_edgeIndifferent {n : ℕ} (Γ : SimpleGraph (Fin n)) (h : Γ.IsAcyclic) :
    EdgeIndifferent Γ

theorem edgeIndifferent_iff_isAcyclic {V : Type*} [Finite V] (Γ : SimpleGraph V) :
    EdgeIndifferent Γ ↔ Γ.IsAcyclic
```

## What is quantified

[Basic.lean](PressingSequences/Basic.lean) implements [Definitions 1–4](https://arxiv.org/pdf/2612.12450v1#page=2)
and [Definition 9](https://arxiv.org/pdf/2612.12450v1#page=7).
For **each** vertex coloring $c$, take **any** two symmetric matrices with diagonal $c$
and nonzero off-diagonal entries exactly on the edges of $\Gamma$.
Their sets of successful lists must be equal. A legal list uses a nonzero square pivot
at each step, equivalent here to a pivot of $1$. A successful list also leaves
the zero matrix. It need not use every vertex. The empty list succeeds precisely
on the zero matrix.

## Why signs suffice on a forest

[Switching.lean](PressingSequences/Switching.lean) proves the result on any finite
vertex type. For two realizations $G,G'$, give each edge $xy$ the sign
$r_{xy}=G'_{xy}G_{xy}$. Each nonzero element of $\mathbb F_3$ is its own inverse.

1. Delete an edge $uv$ and find signs $d_x$ on the smaller forest by induction.
   The edge is a bridge, so $u$ and $v$ now lie in different components.
   Multiply every sign in the component of $u$ by $r_{uv}d_ud_v$.
   This restores $d_ud_v=r_{uv}$ and preserves all previous edge products.
   With no edges, take every sign to be $1$.
2. With $D=\operatorname{diag}(d)$ we have $G'=DGD$. This holds on edges by
   construction, on nonedges by vanishing, and on the diagonal since $d_x^2=1$.
3. Pressing $v$ commutes with the switch. Indeed, the correction term transforms as

   $$
   \frac{(d_xd_vG_{xv})(d_yd_vG_{yv})}{d_v^2G_{vv}}
   =d_xd_y\frac{G_{xv}G_{yv}}{G_{vv}}.
   $$

   Thus after every prefix the same $D$ relates the matrices. Their diagonal
   entries agree, and switching twice returns the original matrix.

Consequently every list is legal on both matrices or on neither, and the final
matrix vanishes for one exactly when it vanishes for the other. The intermediate
support may have cycles. The argument uses acyclicity only at the start.

## How a cycle detects one sign

[Cycles.lean](PressingSequences/Cycles.lean) proves [Proposition 4](https://arxiv.org/pdf/2612.12450v1#page=8)
for any chosen edge $uv$ on a cycle. Give every edge color $1$ in the first
matrix. In the second matrix change only $uv$ to $-1$.

Delete $uv$ **only to choose the path**. In the original matrices, press the
internal vertices of a shortest remaining path from $u$ to $v$, in order.
Each press creates a nonzero edge from $u$ to the next vertex. A shortest
path has no chords, so the new entry cannot cancel an old one before the
last internal vertex. At that last press both $uv$ entries receive the same
nonzero correction. Exactly one becomes zero, since the two original values
are $1$ and $-1$.

Now prescribe $v$ and then $u$. A legal two-step continuation requires the
current color at $u$ to be $1+G_{uv}^2$. The colors at $u$ still agree, but
the squares differ. Thus the same continuation cannot work for both.

[Completion.lean](PressingSequences/Completion.lean) supplies the common
initial diagonal. Append the other vertices in any order and choose colors
backwards so the whole list succeeds on the first matrix. To prepend a press
at $x$, set its color to $1$ and add $G_{ix}^2$ to the desired residual color
at each $i\ne x$. This proves that the distinguishing list can be a full
permutation, including all vertices outside the cycle.

## Reproduce

From this directory with Lean 4.34.1 and the pinned Mathlib revision, run

```sh
lake exe cache get
lake --wfail build
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env leanchecker --verbose PressingSequences
```

[Audit.lean](Audit.lean) checks both signatures and proves equivalence to a
direct formulation with equal diagonals and recursion on lists. It also checks
the four-vertex example on page 2 and rejects any library declaration that
depends on axioms outside `propext`, `Classical.choice` and `Quot.sound`.
[AXIOMS.txt](AXIOMS.txt) records its output. For a kernel replay including
the imports, run `lake env leanchecker --fresh --verbose PressingSequences`.
See [JOURNAL.md](JOURNAL.md) for how the proof was developed.

## Who did what

Tomasz Hoogendijk chose this problem from an AI-generated shortlist, directed the
project and decided to publish the result. The diagonal switching argument for the
forest direction was suggested by Claude (Anthropic) while scouting open questions.
OpenAI Codex wrote the Lean proof, the converse and this text. Claude then checked
the statement against the paper and rebuilt the package independently.
