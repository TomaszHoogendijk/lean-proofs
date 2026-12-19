# Counterexamples to the minimum-distance conjecture for cubic residue codes

**Conjecture 1 is false.** At $p=37$ the binary double circulant cubic
residue code has a nonzero word of weight 12, whereas the conjecture
predicts $d(CP)=13$. A second example at $p=61$ gives $d(CP)\le 14<21$.

In [Conjecture 1](https://arxiv.org/html/2612.19877v2#Thmconjecture1),
Ma, Zhang and Du predict equality in the upper bound of
[Theorem 4(iii)](https://arxiv.org/html/2612.19877v2#Thmtheorem4) when
$s,t$ are odd. Both examples satisfy the hypotheses and make the
inequality strict.

**Prior work.** The same weight-12 word at $p=37$ was found and checked in Lean
earlier by [the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing) (issue #44862, PR #44931) and lean4human, on
18 December 2026. This package is an independent Lean proof.

| $p$ | $s$ | $t$ | $4p=s^2+27t^2$ | Word weight | $(p+2)/3$ |
|---:|---:|---:|---|---:|---:|
| 37 | −11 | 1 | 148 = 121 + 27 | 6 + 6 = 12 | 13 |
| 61 | 1 | 3 | 244 = 1 + 243 | 8 + 6 = 14 | 21 |

## Checking the words

Positions are numbered from 0 in each block. Let $H$ be the nonzero cubes
modulo $p$. As in [§2.1](https://arxiv.org/html/2612.19877v2#S2.SS1), the
entry $A_{ij}$ is 1 exactly when $j-i\in H$. For message support $S$, the
support of $mA$ consists of the positions that occur in an odd number of the
translates $i+H$ for $i\in S$.

| $p$ | Message support | Support of $mA$ |
|---:|---|---|
| 37 | `{3, 12, 18, 20, 32, 34}` | `{4, 6, 9, 11, 24, 28}` |
| 61 | `{1, 4, 7, 21, 40, 54, 57, 60}` | `{1, 9, 25, 36, 52, 60}` |

[CubicResidueCodes.lean](CubicResidueCodes.lean) defines `CP p` as the
range of $m\mapsto(m,mA)$ and `minDistance` as the infimum of the Hamming
weights of nonzero codewords. It proves that this infimum is attained
for $p>0$. Lean checks the cube sets, every coordinate of each product,
the weights, and the number-theoretic hypotheses. The proof uses only
upper bounds and leaves both exact minimum distances undetermined.

The theorem `conjecture1_false` uses 37. The independent proof
`conjecture1_false_at_61` uses 61. To reproduce the second search, run
`python3 find61.py`. The Lean proof reads no output from the script.

## Reproducing the Lean checks

The project pins Lean 4.34.1 and Mathlib in `lean-toolchain` and
`lake-manifest.json`. With Lean managed by elan, run these commands from
the repository root.

```sh
cd cubic-residue-codes
lake exe cache get Mathlib.Data.Matrix.Mul Mathlib.Data.ZMod.Basic \
  Mathlib.InformationTheory.Hamming Mathlib.Order.Lattice.Nat Mathlib.Tactic.NormNum
lake --wfail build
lake env leanchecker -v CubicResidueCodes
```

For a longer check that also replays the imports in an empty environment,
run `lake env leanchecker --fresh -v CubicResidueCodes`.

The build prints the axiom dependencies of both theorems.

```text
'conjecture1_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'conjecture1_false_at_61' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AI assistance

The counterexample at 37 was found by Claude (Anthropic) while scouting open
questions. OpenAI Codex wrote the Lean proof, found the second example at 61 and
wrote this text. Claude then checked the statement against the paper,
recomputed both codewords and rebuilt the package independently.
Tomasz ran the experiment: he set the direction and quality bar and chose this problem from AI-suggested shortlists.
