# Sums and differences of one set, the reverse direction: an exponent below 4/3

For every finite set $A$ with at least two elements in an abelian group,

```math
\boxed{\lvert A+A\rvert\le\lvert A-A\rvert^{4/3-106/66495}}.
```

Here $A+A$ is the set of all sums $a+b$ and $A-A$ the set of all differences $a-b$ with $a,b\in A$. Usually there are more differences than sums, but not always: $A=\lbrace 0,2,3,4,7,11,12,14\rbrace$ has 26 sums and 25 differences. The exponent is $4/3-106/66495=29518/22165\approx1.33174$. Freiman and Pigarev proved the bound with exponent $4/3$ in 1973. The first of the three parts of the proof gives the exponent $4/3-2/1377$ on its own.

The other direction, $\lvert A-A\rvert\le\lvert A+A\rvert^{4/3-1/912}$, is in [freiman-pigarev](../freiman-pigarev/). [Tao's list of optimization constants](https://teorth.github.io/optimizationproblems/constants/3e.html) records that direction as constant 3e. On 23 December 2026 its page mentions the direction proved here as a companion constant, the least $C$ with $\lvert A+A\rvert\le\lvert A-A\rvert^{C}$ for all finite nonempty sets of integers, gives $4/3$ as its upper bound and does not record it separately. This folder proves that this least $C$ is at most $4/3-106/66495\lt 4/3$.

**Prior work.** The exponent $4/3$ is due to G. A. Freiman and V. P. Pigarev, *The relation between the invariants R and T* (Russian), Kalinin. Gos. Univ., Moscow, 1973, pp. 172–174. [Ruzsa (2016)](https://arxiv.org/abs/1601.04146) states both directions, $\lvert A+A\rvert^{3/4}\le\lvert A-A\rvert\le\lvert A+A\rvert^{4/3}$, and calls these the best exponents known. [Cutler, Pebody and Sarkar (2024)](https://arxiv.org/abs/2402.18297), Section 4.5, quote the same two bounds. The best construction known is due to D. Penman and M. Wells, *On sets with more restricted sums than differences*, Integers 13 (2013), #A57, Theorem 20: a set of 67 integers with 383 sums and 321 differences, so the least exponent is at least about $1.0306$. If both sides are first divided by $\lvert A\rvert$, the question is a different one, constant 3d of Tao's list, and [Lin and Li (2026)](https://arxiv.org/abs/2607.27199) proved that the classical exponent $2$ is the best possible there. The proof here works with Shannon entropy and conditionally independent copies, as in the entropy method for two sets of [Kleinwaks](https://hexagonmath.org/2610.00135v1) and [Tomar](https://hexagonmath.org/2611.00469v1) and the copies of [Katz and Tao (1999)](https://arxiv.org/abs/math/9906097). The two-set bounds also apply to one set, but they do not go below $4/3$. The proof uses the minimal-growth argument of [Petridis](https://arxiv.org/abs/1101.3507) and an information inequality from a family due to Matúš, see [Kaced and Romashchenko, Theorem 2](https://arxiv.org/abs/1207.5742). As far as I know, this result is new. A search on 23 December 2026 of Tao's list and its pull requests, arXiv, Zenodo, Palomar and GitHub found no upper bound below $4/3$ for this direction.

**Status.** Lean checks every step of the proof. Apart from Lean, the proof has been read only by AI. No human mathematician has checked it yet.

## How the proof works

Write $n=\lvert A\rvert$. Two classical facts give the exponent $4/3$: there are at most $n^2$ sums, and $n\lvert A+A\rvert\le\lvert A-A\rvert^2$. Both are close to equality only when $A$ has about $n^2$ sums and about $n^{3/2}$ differences, so the proof has to rule out such sets.

It takes one pair $(x,y)$ of elements of $A$ for each sum, picks one of these pairs at random and moves each endpoint while keeping the other fixed. Near the exponent $4/3$, the two moves together would reveal a substantial amount about the starting pair. But one move alone shares almost all its information with a difference, and an information inequality with five conditionally independent copies gives an upper bound that rules this out. This is Part I, with the exponent $4/3-2/1377$. Parts II and III keep terms that Part I discards and also use the inequality with eight copies, which gives $4/3-106/66495$. The written proof is in [PROOF.md](PROOF.md).

## What Lean proves

All names below are in the namespace `FP`. The sets are `Finset`s in any type with `AddCommGroup` and `DecidableEq`, and `A + A`, `A - A` are Mathlib's pointwise sums and differences.

| Lean result | Statement |
|---|---|
| [`reverse_theorem`](FreimanPigarevReverse/CrossMain.lean) | The theorem above, `FP.ReverseStatement`, for every finite set with at least two elements |
| [`reverse_rpow`](FreimanPigarevReverse/CrossMain.lean) | The same bound for every nonempty finite set |
| [`C_3e_rev_bounds`](FreimanPigarevReverse/CrossMain.lean) | $1\le C\le4/3-106/66495\lt 4/3$ for the least admissible exponent $C$, `C_3e_rev`, defined as on Tao's page |
| [`rev2_theorem`](FreimanPigarevReverse/Rev2Main.lean) | Part I on its own: the exponent $4/3-2/1377$, `FP.Reverse2Statement` |
| [`copy5`](FreimanPigarevReverse/Copy5.lean), [`copy8`](FreimanPigarevReverse/Copy8.lean) | The information inequality (R9) of Part I, §5, with five copies, and its version with eight copies from Part II, §2, for any law of five variables and conditional on one of them |
| [`partner`](FreimanPigarevReverse/Partner.lean) | The fresh partner (R3) of Part I, §3, for any law |
| [`cross_log`](FreimanPigarevReverse/CrossFinal.lean) | Part III, §4: $22165\log\lvert A+A\rvert\le29518\log\lvert A-A\rvert$, in entropy form |

A reader only has to check the statement, not the proof. It is in [RStatement.lean](FreimanPigarevReverse/RStatement.lean): `ReverseStatement`, `IsAdmissible3eRev` and `C_3e_rev`, and `Reverse2Statement` for Part I. [Audit.lean](Audit.lean) prints these definitions, the main results and their axioms, and [AXIOMS.txt](AXIOMS.txt) is its output. Only `propext`, `Classical.choice` and `Quot.sound` occur. There is no `sorry` and no `native_decide`.

Part II's own exponent, $4/3-53/34350$, is not stated separately: its estimates (N1)–(N6) enter the final step through (I2) and (I4) of Part III.

## Files

| File | Lines | Part of the proof |
|---|---:|---|
| [RStatement.lean](FreimanPigarevReverse/RStatement.lean) | 39 | The two statements and the companion constant |
| [FinDist.lean](FreimanPigarevReverse/FinDist.lean) | 599 | Finitely supported laws, Shannon entropy, submodularity, conditionally independent gluing |
| [Forms.lean](FreimanPigarevReverse/Forms.lean) | 819 | Entropy of named integer linear forms, gluing on coordinates, decoding an edge from its difference, duplication |
| [Stages.lean](FreimanPigarevReverse/Stages.lean), [DupTools.lean](FreimanPigarevReverse/DupTools.lean), [PartCTools.lean](FreimanPigarevReverse/PartCTools.lean), [Coords.lean](FreimanPigarevReverse/Coords.lean) | 358 | Copy laws, conditional independence and coordinate tools |
| [RTools.lean](FreimanPigarevReverse/RTools.lean) | 141 | Graphs in which the sum of an edge determines the edge, and the bounds by $\log\lvert A\rvert$ and $\log\lvert A-A\rvert$ |
| [RSetup.lean](FreimanPigarevReverse/RSetup.lean) | 117 | Part I, §1: one pair per sum, the uniform law on these pairs, and $n\lvert A+A\rvert\le\lvert A-A\rvert^2$ (Ruzsa's triangle inequality from Mathlib) |
| [Moves.lean](FreimanPigarevReverse/Moves.lean), [MoveRows.lean](FreimanPigarevReverse/MoveRows.lean) | 720 | The two moves, glued along the starting pair, their symmetries, and the entropy facts about them |
| [Partner.lean](FreimanPigarevReverse/Partner.lean) | 220 | Part I, §3 (generated): the fresh partner (R3) |
| [PCopy.lean](FreimanPigarevReverse/PCopy.lean) | 220 | Part I, §3 (generated): two copies of the first endpoint given the displacement |
| [CopyDefs.lean](FreimanPigarevReverse/CopyDefs.lean), [Copy5.lean](FreimanPigarevReverse/Copy5.lean) | 533 | Part I, §5: the inequality (R9) with five copies (Copy5.lean is generated) |
| [Copy8.lean](FreimanPigarevReverse/Copy8.lean) | 783 | Part II, §2 (generated): the same inequality with eight copies |
| [RForms.lean](FreimanPigarevReverse/RForms.lean), [RInst.lean](FreimanPigarevReverse/RInst.lean) | 471 | Generated: the 46 named variables of the proof, and the general lemmas applied to the moves |
| [RIneq1.lean](FreimanPigarevReverse/RIneq1.lean), [RIneq2.lean](FreimanPigarevReverse/RIneq2.lean), [RIneq3.lean](FreimanPigarevReverse/RIneq3.lean), [RFinal.lean](FreimanPigarevReverse/RFinal.lean) | 4226 | Part I (generated): the estimates (R1), (R2), (R5), (R10)–(R12) and (R15) in both orientations, and §9 |
| [Rev2Main.lean](FreimanPigarevReverse/Rev2Main.lean) | 77 | Part I: the exponent $4/3-2/1377$ |
| [RXInst.lean](FreimanPigarevReverse/RXInst.lean), [RXIneq1.lean](FreimanPigarevReverse/RXIneq1.lean) to [RXIneq6.lean](FreimanPigarevReverse/RXIneq6.lean) | 4048 | Parts II and III (generated): eight copies, five copies given the moved witness, and the estimates (I1)–(I4) and (I7) in both orientations |
| [CrossFinal.lean](FreimanPigarevReverse/CrossFinal.lean) | 92 | Part III, §4 (generated): the final combination |
| [CrossMain.lean](FreimanPigarevReverse/CrossMain.lean) | 66 | The theorem and the companion constant |

Each estimate of the written proof is a list of entropy facts: submodularity, conditional independence, equal laws, symmetries of the moves, and decoding a pair from its sum. The general lemmas are proved once for any law and then applied to the moves. Every estimate is proved once for each orientation, and the two are added. The weights that combine the estimates are found by a linear program and need not be the ones in the text, because Lean checks the combination. The numbered steps of the text that the table does not list are not stated separately in Lean.

## Reproduce

From this directory, with Lean and Lake available through elan, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The build takes five to ten minutes on four cores after the Mathlib cache is downloaded. It needs a machine with about 16 GB of memory, because the largest file, Copy8.lean, uses up to 11 GB on its own. To replay every module with the kernel, run

```sh
for f in FreimanPigarevReverse/*.lean; do lake env leanchecker FreimanPigarevReverse.$(basename "$f" .lean); done
```

The 18 generated files are written by the Python scripts in [scripts](scripts), one `have` per entropy fact. The scripts need not be trusted, because Lean checks every fact. They need numpy and scipy, whose linear-program solver picks the facts and their exact weights. These commands reproduce the files byte for byte, the last one the 14 files of the estimates:

```sh
python3 scripts/gen_partner.py FreimanPigarevReverse/Partner.lean
python3 scripts/gen_pcopy.py FreimanPigarevReverse/PCopy.lean
python3 scripts/gen_copy.py 5 FreimanPigarevReverse/Copy5.lean
python3 scripts/gen_copy.py 8 FreimanPigarevReverse/Copy8.lean
python3 scripts/gen_cross.py write FreimanPigarevReverse 6
```

They were tested with Python 3.13, numpy 2.5 and scipy 1.18.

The project pins Lean 4.37.1 in [lean-toolchain](lean-toolchain) and Mathlib v4.37.1, commit [58f6e1a](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), in [lake-manifest.json](lake-manifest.json).

## Who did what

Tomasz Hoogendijk chose this problem from an AI-generated shortlist, directed the project and decided to publish the result. Claude (Anthropic) proposed the problem while scouting, with this direction as a fallback. ChatGPT (OpenAI) found the proof. An independent Claude reading found no gap, and Claude wrote the Lean proof and this page.
