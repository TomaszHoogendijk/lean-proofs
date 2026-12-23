# Sums and differences of one set: an exponent below 4/3

For every finite set $A$ with at least two elements in an abelian group,

```math
\boxed{\lvert A-A\rvert\le\lvert A+A\rvert^{4/3-1/912}}.
```

Here $A+A$ is the set of all sums $a+b$ and $A-A$ the set of all differences $a-b$ with $a,b\in A$. For example, $A=\lbrace 0,1,3\rbrace$ has six sums and seven differences. The exponent is $4/3-1/912=405/304\approx1.33224$. Freiman and Pigarev proved the bound with exponent $4/3$ in 1973. The reverse direction, $\lvert A+A\rvert\le\lvert A-A\rvert^{4/3-106/66495}$, is in [freiman-pigarev-reverse](../freiman-pigarev-reverse/).

For finite nonempty sets of integers, the least exponent that always works is constant 3e of [Tao's list of optimization constants](https://teorth.github.io/optimizationproblems/constants/3e.html), Problem 6.43 of [arXiv 2511.02864](https://arxiv.org/abs/2511.02864). On 23 December 2026 the list gives $4/3$ as the best upper bound and about $1.2726$ as the best lower bound. This folder proves $C_{3e}\le4/3-1/912\lt 4/3$.

**Prior work.** The exponent $4/3$ is due to G. A. Freiman and V. P. Pigarev, *The relation between the invariants R and T* (Russian), Kalinin. Gos. Univ., Moscow, 1973, pp. 172–174. Tao's list spells the second name Pigaev. Ruzsa's triangle inequality gives the weaker exponent $3/2$. The proof here works with Shannon entropy and conditionally independent copies, as in the entropy method for two sets of [Kleinwaks](https://hexagonmath.org/2610.00135v1) and [Tomar](https://hexagonmath.org/2611.00469v1) and the copies of [Katz and Tao (1999)](https://arxiv.org/abs/math/9906097). The two-set bounds do not go below $4/3$ for one set. As far as I know, this result is new. A search on 23 December 2026 of Tao's list and its pull requests, arXiv, Zenodo, Palomar and GitHub found no upper bound below $4/3$ for this question.

**Status.** Lean checks every step of the proof. Apart from Lean, the proof has been read only by AI. No human mathematician has checked it yet.

## How the proof works

Write $n=\lvert A\rvert$. Two classical facts give the exponent $4/3$: there are at most $n^2$ differences, and $n\lvert A-A\rvert\le\lvert A+A\rvert^2$. Both are close to equality only when $A$ has about $n^2$ differences and about $n^{3/2}$ sums, so the proof has to rule out such sets.

It takes one pair $(a,b)$ for each difference, picks one of these pairs at random and builds conditionally independent copies of it. One collision between two equal sums gives a random translation that takes the sum of a random pair to another sum. Near the exponent $4/3$, this translation would have entropy about $\log n$ or more while revealing very little about the sum. A "translated square" inequality shows that this is impossible. The written proof is in [PROOF.md](PROOF.md).

## What Lean proves

All names below are in the namespace `FP`. The sets are `Finset`s in any type with `AddCommGroup` and `DecidableEq`, and `A + A`, `A - A` are Mathlib's pointwise sums and differences.

| Lean result | Statement |
|---|---|
| [`main_theorem`](FreimanPigarev/Main.lean) | The theorem above, `FP.MainStatement`, for every finite set with at least two elements |
| [`rpow_bound`](FreimanPigarev/Main.lean) | The same bound for every nonempty finite set |
| [`C_3e_bounds`](FreimanPigarev/Main.lean) | $1\le C_{3e}\le4/3-1/912\lt 4/3$, with `C_3e` defined as on Tao's list |
| [`square`](FreimanPigarev/SquareIneq.lean) | The translated square (T1) of Section 2, for any law of $(U,V,Z)$ in which $U-V$ determines $(U,V)$ |
| [`collision`](FreimanPigarev/CollisionIneq.lean) | The estimates (S2), (S3) and (S6) of Sections 3 and 4 |
| [`final912`](FreimanPigarev/Resample.lean) | Section 5: $912\log\lvert A-A\rvert\le1215\log\lvert A+A\rvert$, in entropy form |

A reader only has to check the statement, not the proof. It is in [Statement.lean](FreimanPigarev/Statement.lean): `MainStatement`, `IsAdmissible3e` and `C_3e`. [Audit.lean](Audit.lean) prints these definitions, the two main results and their axioms, and [AXIOMS.txt](AXIOMS.txt) is its output. Only `propext`, `Classical.choice` and `Quot.sound` occur. There is no `sorry` and no `native_decide`.

## Files

| File | Lines | Part of the proof |
|---|---:|---|
| [Statement.lean](FreimanPigarev/Statement.lean) | 31 | The statement and constant 3e |
| [FinDist.lean](FreimanPigarev/FinDist.lean) | 599 | Finitely supported laws, Shannon entropy, submodularity, conditionally independent gluing |
| [Forms.lean](FreimanPigarev/Forms.lean) | 819 | Entropy of named integer linear forms, gluing on coordinates, decoding an edge from its difference, duplication |
| [Stages.lean](FreimanPigarev/Stages.lean), [DupTools.lean](FreimanPigarev/DupTools.lean), [PartCTools.lean](FreimanPigarev/PartCTools.lean), [Coords.lean](FreimanPigarev/Coords.lean) | 358 | Copy laws, conditional independence and coordinate tools |
| [Square.lean](FreimanPigarev/Square.lean) | 250 | Section 2: the square of conditional copies, its four cross edges and two symmetries |
| [SquareIneq.lean](FreimanPigarev/SquareIneq.lean) | 425 | Section 2 (generated): the inequality (T1) |
| [Collision.lean](FreimanPigarev/Collision.lean) | 484 | Section 3: the copies $z$, $(b,e)$, $a$, the six edges (S1) and the exchange $(c,d)\leftrightarrow(b,e)$ |
| [CollisionIneq.lean](FreimanPigarev/CollisionIneq.lean) | 381 | Sections 3 and 4 (generated): (S2), (S3) and (S6) |
| [Resample.lean](FreimanPigarev/Resample.lean) | 268 | Section 5: the resampled pair and the final estimate |
| [Main.lean](FreimanPigarev/Main.lean) | 204 | Section 1: one pair per difference, $n\lvert A-A\rvert\le\lvert A+A\rvert^2$, the theorem and constant 3e |

Each estimate of the written proof is a list of entropy facts: submodularity, conditional independence, equal laws, and decoding. The averages over the two orientations of the square in Section 2 are proved once for each orientation and added.

## Reproduce

From this directory, with Lean and Lake available through elan, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The build takes about a minute after the Mathlib cache is downloaded. To replay every module with the kernel, run

```sh
for f in FreimanPigarev/*.lean; do lake env leanchecker FreimanPigarev.$(basename "$f" .lean); done
```

The two generated files are written by the Python scripts in [scripts](scripts), one `have` per entropy row. The scripts need not be trusted, because Lean checks every row. `python3 scripts/gen_square.py FreimanPigarev/SquareIneq.lean` and `python3 scripts/gen_collision.py FreimanPigarev/CollisionIneq.lean` reproduce them byte for byte.

The project pins Lean 4.37.1 in [lean-toolchain](lean-toolchain) and Mathlib v4.37.1, commit [58f6e1a](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), in [lake-manifest.json](lake-manifest.json).

## Who did what

Tomasz Hoogendijk chose this problem from an AI-generated shortlist, directed the project and decided to publish the result. Claude (Anthropic) proposed the problem while scouting. ChatGPT (OpenAI) found the proof. Claude checked it by hand, a second, independent Claude reading also found no gap, and Claude wrote the Lean proof and this page.
