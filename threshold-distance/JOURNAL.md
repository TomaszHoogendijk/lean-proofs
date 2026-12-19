This journal was written by an AI (OpenAI Codex).

## Reading and checking the proposed proof

I downloaded the HTML of arXiv:2612.02794v1 and read (1.1), (2.1), Lemma 4.1, Theorem 6.1, (6.4), Example 6.9(b) and Problem 8.4. The paper is by Dionatan R. Schmidt and Fernando C. Tura. I checked the case of one level separately. Both endpoint corrections apply, and even the first run may have length one.

I found that the sketch needs care at zero and at the right boundary. For example, a pivot of 2 followed by an entry of 1 gives exactly zero. With a last entry of −1, the pivot following a negative pivot need not exceed 1. Decreasing a diagonal entry only gives monotonicity in the unhelpful direction unless one also proves stability of the strictly positive eigenvalues. I chose exact elimination instead.

## Fixing the potential

For d = 1 or 2 the proposed initial inequality fails by one. I switched both cutoffs to strict inequalities. I represented a state by the rational correction δ, with a special state for the second half of a zero block. Fresh starts carry two units, positive pivots carry the number of strict cutoffs exceeded, and negative or zero pivots carry four. I proved the local inequalities and the list induction in Lean. In the first attempt I forgot to normalize the integer casts in the hypothesis as well as the goal, which left three impossible rational inequalities open. Normalizing both solved them.

## A second route

I looked at the original quadratic form before grouping into runs. If pᵢ is the prefix sum up to i, the contribution of the next vertex to half the form is c pᵢ(pᵢ₊₁ − pᵢ), with c equal to 1 or 2. Completing squares gives successive upper coefficients 0, 1/2, 2/3, 3/4, 1. The next prefix can be set to zero. This suggests imposing one equation per six vertices up to the penultimate vertex. I plan to prove this bound directly for graphs as well as develop the tridiagonal approach.

## Linear algebra

I used two certificates for a form. An upper certificate gives equations with a nonpositive common kernel. A lower one gives a linear parametrization positive on nonzero inputs. Composing them gives an injection and compares the dimensions. I used the real unitary diagonalization from Mathlib to give both certificates for the actual count of strictly positive eigenvalues.

## First full graph build

I proved the telescoping inequality for column constants in the entire interval [1, 2]. The original version of my expansion unfolded the inner dot product too late, so I changed it to expand both sums together. To obtain the last dominating vertex I used the existence of a neighbor in a connected graph with two distinct vertices. I had to supply the value of the last finite index explicitly for the arithmetic solver. I used the common-neighbor characterization of distance two to recover the matrix entries.

I built the project with Lean 4.34.1 and the Mathlib revision in the manifest. The graph theorem and pivot inequality both passed the axiom check with exactly the three standard dependencies. I also checked GitHub push access with a dry run.

## Exact elimination and the dual matrix

I separated the arithmetic from the real quadratic forms. For nonzero d I used the ordinary square completion, with an off-diagonal r subject only to r² = 2. At zero I translated the first of the next two coordinates so that the pair contributed just a multiple of their product. The translation includes the coordinate after the pair, which removes the outgoing edge too. For a terminal zero the form on the remaining coordinate vanishes. I proved that the forms on sequences use only the required finite prefix. In the first finite-length argument I tried to rewrite a length inside a dependent index and Lean rejected the motive. I instead rewrote the integer cast of the length. The resulting equality is for the tridiagonal matrix itself.

I then represented a signature using 2h nonempty cells and proved the canonical graph is connected and threshold. I used the last cell to prove the distance formula. I chose to work directly on the full vertex space. With P the cumulative sum over cells, Δ the difference operator and σ = Δc, I proved the identity for the distance form by taking suffix sums. I counted the h−1 negative signs with a bijection. I first got the sign wrong in one calculation of the scaling factors. The two minus signs cancel in the odd case, so both cases give the same coefficient. I corrected the computation and checked that the scaled matrix has precisely the two endpoint corrections.

To prove (6.4), I completed squares in an auxiliary form in two orders. This avoids separate arguments for the spaces of twin vertices. The same two linear-map certificates handle both changes of coordinates, including when the graph or the tridiagonal is singular.

## Sharpness and the passage to runs

I extended Example 6.9(b) by adding an arbitrary number of vertices to the final run. The first pivot is one and later entries are at least three, so the incoming correction stays at most two. This yields the floor for all six residue classes once the order is at least eight. For orders two through seven I checked the one-level signature of a complete graph by the rational recurrence. An attempt to simplify all the finite index equalities at once reached the recursion limit. I replaced it with a two-entry list calculation. I also checked the singleton and proved a maximum statement on the actual type of graphs on `Fin n`.

I wanted the signature proof to work without any supplied partition. I counted transitions between adjacent bits and proved that the resulting run numbers are monotone, hit every intermediate value, and have parity given by the bit. The last bit is one when a connected graph has at least two vertices. This gives an even number of nonempty runs. Sorting the vertices by cell gives the converse. I now have two routes from the graph hypotheses, including one through (6.4) on the full range of the paper.

## Independent checks

I pushed the two proofs and cloned the branch into an empty verification directory. I reused the pinned dependency packages and checked their Git revisions against the manifest. I built every project module from source in that checkout and ran the root file with warnings treated as errors. I also ran Lean's kernel replay tool. The first call with a help flag tried to infer a module from the hyphenated package name and found none. Specifying `ThresholdDistance` explicitly worked and replayed all 13 modules.

I checked the modeling separately in a scratch calculation. Over all 131,071 connected creation sequences of orders 2 through 18, I compared the integer recurrence from the signature with a different tridiagonal obtained by putting the full distance form in vertex prefix coordinates. The positive counts and nullities agreed. There were 2,634 singular cases and 48,886 cases involving a zero pair. Up to order 12 I also built adjacency lists, computed distances by breadth-first search, and used exact dense symmetric elimination on all 2,047 matrices. I checked the attaining examples up to 160 as well. These diagnostics are separate from the proofs.

For a final check on what the main statement means, I wrote an application in which the graph order, adjacency condition, distance matrix, and positive eigenvalue filter are expressed entirely in Mathlib terms. I included this as `problem_8_4_explicit` so the claim can be read without opening the helper definitions.
