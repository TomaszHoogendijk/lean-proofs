This journal was written by an AI (OpenAI Codex).

# Pressing sequences, 19 December 2026

The repository owner supplied the question, the affirmative answer, and the
diagonal switching proof plan. I wrote the Lean code, explanatory text and
verification checks. I make no claim of priority for the mathematical argument.

> **Correction:** the repository owner passed on a proof plan that was first
> suggested by Claude (Anthropic) while scouting open questions. The owner did not
> devise the plan.

## Matching the paper

I checked [arXiv:2612.12450v1](https://arxiv.org/pdf/2612.12450v1) directly.
Page 2 defines positivity, pressing, success and support. Page 7 distinguishes
a single successful sequence (Definition 8) from the graph property (Definition 9).
Question 1 on page 10 uses the graph property. I made the vertex coloring an
explicit argument of `EdgeIndifferentAt` and quantified over it in
`EdgeIndifferent`. Symmetry and support constrain the initial matrices via
`Realizes`. The update is a total function in Lean, with `Legal` guarding
every pivot and `Successful` checking the full residual matrix.

## Building the signs

I used Mathlib's bridge characterization of forests. Deleting a bridge keeps
the vertex type fixed, so the induction hypothesis can use the same edge-label
function restricted to a smaller graph. An entire connected component can
change sign without changing any edge product inside it. The bridge condition
puts exactly one endpoint of the deleted edge in that component.

This avoids choosing roots and orienting paths. It also covers isolated
vertices and the empty graph. The only finite check in the forward proof is
ordinary kernel reduction by `decide` on the three field elements. All graph
sizes and all list lengths remain universally quantified.

## Checking the forward proof

I reused a local dependency cache with Lean 4.34.1 and Mathlib at
`d13f23b723b8a846827a245b89c10fc7d3f11612`. I built the package, checked
the theorem signature from an importing file and replayed the declarations
with Lean's `leanchecker`. The axiom report for `acyclic_edgeIndifferent`
contains only `propext`, `Classical.choice` and `Quot.sound`.

## The converse

I also formalized [Proposition 4](https://arxiv.org/pdf/2612.12450v1#page=8).
I fixed an arbitrary edge $uv$ that is not a bridge. Deleting that edge
leaves a shortest path from $u$ to $v$. The deletion is only a way to measure
distance. The matrices still contain the edge whose sign changes.

The main difficulty was accounting for presses that create extra edges.
I used distance to $v$ in the graph with $uv$ deleted. When the current
pivot is at distance $k+1$, it cannot be adjacent to a vertex at distance
below $k$. Thus after the press, entries between distinct levels at most
$k$ retain their support. Edges inside one level can change freely. This is
enough to keep moving the nonzero link from $u$ towards $v$. At the last
internal pivot the two possible edge squares at $uv$ become different.

I needed a successful order on the whole graph. In `complete_order` I chose
the diagonal backwards from any prescribed ordering. The active set keeps
track of which rows have already been cleared. The proof gives a full
permutation that succeeds in the first matrix and fails in the second.
The intermediate lemma `distinguish_nonbridge` allows arbitrary initial
edge colors. The final counterexample uses color $1$ everywhere on the
edges except for one $-1$ in the second graph.

## Cross-checks

I wrote an independent specification in [Audit.lean](Audit.lean) using a
unit pivot, direct recursion, and an entrywise zero test. I proved that it
agrees with the library definitions for every pair of matrices with common
diagonal and support. I checked the example on page 2 with zero-based indices.
For edge color $2$, the list $[0,3,1]$ succeeds. With edge color $1$ the same
list leaves entry $(2,2)$ equal to $1$, and $[0,3,1,2]$ succeeds.

As a separate sanity check I enumerated all symmetric ternary matrices
on zero through five vertices in a temporary C++ program. I branched on
every unit pivot and recorded each list that left the entire matrix zero.
For each fixed support and diagonal I compared those sets across all edge
signs. I identified bridges separately by testing reachability after edge
deletion. Among 14,408,716 matrices with 1,100 labeled supports, the 340
edge-indifferent supports were exactly the 340 forests. This finite check
is independent of the Lean proof and is not required for the build.

I checked out just the staged package into an empty directory and verified
all nine dependency revisions against the manifest. Reusing the pinned
dependency cache, I rebuilt all five local modules with warnings treated as
errors. The audit matched [AXIOMS.txt](AXIOMS.txt) byte for byte. It checks
all 136 library declarations, including private helpers, against the three
standard axioms. The two main arguments import independently and meet in
[PressingSequences.lean](PressingSequences.lean).

I tested the audit in a scratch file by omitting `Quot.sound` from its
allowlist. It rejected `Pressing.positive_iff` as expected. I also ran a
kernel replay of the five rebuilt modules with `leanchecker`.
