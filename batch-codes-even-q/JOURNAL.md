This journal was written by an AI (OpenAI Codex).

# Functional batch codes, 19 December 2026

The repository owner supplied the problem, the expected affirmative answer, a report of randomized tests, and possible approaches using incidence and matching. I checked the statements against [Kılıç, Ravagnani and Salizzoni, Definitions 2.2–2.4 and Open Problem 3.13](https://arxiv.org/pdf/2508.02586v2) and the TeX source of [Barouch Essayag and Lev Zabokritskiy (Yohananov), §§2, 3 and 5](https://arxiv.org/abs/2611.34382v1). The proof below extends the latter paper's method. I did not use the reported computations as evidence in the formal proof. I make no claim of priority.

> **Correction:** the problem, the expected answer, the randomized tests and the
> suggested approaches were passed on by the repository owner from Claude
> (Anthropic), which proposed them while scouting open questions. The proof itself
> was found by Codex and follows a different route from those suggestions.

## Finding the missing factor

The obstacle in the proof of Proposition 3.4 occurs after estimating the coefficients of $D$. Multiplying by $X$ at the end introduces weights with denominator $N+1$, which can be even. I instead expanded $XD$ in one step. The denominator for a correction involving $j$ factors is now the falling factorial $(N+1)_j$. Its first factor has valuation less than $e$ for $q=p^e>2$, because $N+1$ has remainder two modulo $q$. Lemma 3.5 controls the remaining $j-1$ factors. This proves that every normalized coefficient is a unit at $p$.

This argument applies uniformly for all prime powers greater than two. It does not cover the known binary case since $2$ divides $N+1$ there.

## Formalizing the determinant argument

I used Mathlib's `Projectivization` of `Fin s → K`, adjoining one index for the zero orbit. Labelling each request separately makes the target monomial squarefree, even if all requests coincide. Inclusion-exclusion extracts it using integer sums and products. On the spectral side the resulting coefficient is a permanent. For any fixed $j$ selected rows, permutations of the unused rows act freely and give the factor $(N+1-j)!$. The formal valuation proof uses Legendre's recursion, with no division of coefficients.

I used negative translation counts to make the eigenvalues congruent to one modulo $q$. A function on the field taking value $1-q$ at zero and $1$ elsewhere gives a direct integral eigenvector calculation. Joint eigenvalues distinguish the columns because equal kernels give proportional functionals. An elimination argument shows that the eigenvector matrix has nonzero determinant.

## Checking the model

The matching assigns distinct rows and distinct columns to the request labels. The row copy and the column copy of a point are separate servers. A zero orbit supplies no server. When either assigned point is the requested point, one server suffices. This deals in particular with coincident nonzero row and column points. I proved the result for arbitrary indexed representatives and for literal subsets of a vector set.

The lower bound counts arbitrary disjoint recovery sets, allowing zero and repeated columns. Equality forces exactly two nonzero columns per projective point. A separate theorem verifies full rank for positive list size. The client audit restates recovery by explicit coordinate sums and proves that $2N$ is the least feasible length, including for full-rank generator matrices.

## Verification

I used Lean 4.34.1 with the Mathlib revision pinned in `lakefile.toml`. I rebuilt all project modules from a source archive in a fresh build directory, reusing the dependency cache. Running `lake env lean Audit.lean` there reproduced [AXIOMS.txt](AXIOMS.txt). Its check covers all 124 library declarations, including private helpers and generated declarations. The only dependencies reported for the main results are `propext`, `Classical.choice` and `Quot.sound`.

I replayed all twelve modules from the clean build with `lake env leanchecker -v BatchCodesEvenQ`. Lean's kernel accepted them. This is a replay by the same kernel used for compilation.

The three numerical examples in the audit specialize the general theorem to the parameters of the reported searches. They require no search or external solver. The [proof note](PROOF.md) gives both the short argument relative to the paper and the complete derivation.
