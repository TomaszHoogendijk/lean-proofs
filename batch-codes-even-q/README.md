# Functional batch codes at list size N + 1

**Yes.** For every prime power $q>2$ and $s\ge 1$,

$$
\operatorname{FB}(s,N+1,q)=2N,\qquad N=\frac{q^s-1}{q-1}.
$$

This includes the even orders $q\ge4$ and dimensions $s\ge3$ left open in [§5 of arXiv:2611.34382v1](https://arxiv.org/abs/2611.34382v1), settling the remaining case of [Open Problem 3.13](https://arxiv.org/pdf/2508.02586v2#page=10). The known binary case is outside this formalization.

**Prior work.** A written proof of the even case by Yongxian Zhang was posted on
Zenodo ([record 24615133](https://zenodo.org/records/24615133)) on 28 November 2026,
before this formalization. A Lean proof by [the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing)
was opened as PR #40877 on 6 December 2026 and merged as PR #45645 on 19 December 2026,
also before ours. This package is an independent Lean proof.
[Zhang's proof](https://zenodo.org/records/24615133) already shows that every optimal
matrix has exactly two nonzero indexed columns per projective point. This Lean
development proves the equivalence in both directions for fields of order greater
than two ([`optimal_iff`](BatchCodesEvenQ/Classification.lean)).

[Read the short proof and the self-contained argument](PROOF.md). The key step is to expand the entire product of $N+1$ linear factors. For $q=p^e>2$, we have $N+1\equiv2\pmod q$, so $v_p(N+1)<e$. The factorial estimate therefore survives the extra factor, including in characteristic two.

## Lean statements

The project uses Lean 4.34.1 and a pinned Mathlib revision. All statements are in `BatchCodesEvenQ`.

```lean
theorem fb_even (q s : ℕ) [Fact (Even q)] (hq : 4 ≤ q) (hs : 3 ≤ s)
    [Fact (IsPrimePow q)] : FB s (N q s + 1) q = 2 * N q s
```

The prime-power hypothesis ensures that a field of order $q$ exists. [`FBOver`](BatchCodesEvenQ/Model.lean) takes the minimum over matrices with arbitrary columns and arbitrary disjoint recovery sets. [`FB`](BatchCodesEvenQ/Minimum.lean) uses Mathlib's `GaloisField` for the numerical field order. The upper bound constructs distinct nonzero columns with locality two.

| Result | Lean declaration |
| --- | --- |
| Numerical equality, general and even orders | [`fb_prime_power` and `fb_even`](BatchCodesEvenQ/Minimum.lean) |
| Equality over any specified finite field of order $>2$ | [`fb_over`](BatchCodesEvenQ/Minimum.lean) |
| Arbitrary representatives, nonzero vector or projective requests | [`doubled_serves` and `projective_serving`](BatchCodesEvenQ/Serving.lean) |
| Literal subsets of a vector set with two nonzero vectors per point | [`server_set`](BatchCodesEvenQ/Classification.lean) |
| All optimal matrices have exactly two columns per point, and conversely | [`optimal_iff`](BatchCodesEvenQ/Classification.lean) |
| Counting bound $2tN\le n(N+1)$ for constant lists | [`counting_bound`](BatchCodesEvenQ/LowerBound.lean) |

## Verification

Run the following from this folder with the pinned toolchain.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v BatchCodesEvenQ
```

[`Audit.lean`](Audit.lean) checks a second formulation using explicit coordinate sums and an actual least element, with and without a full-rank requirement. It checks $FB(3,22,4)=42$, $FB(4,86,4)=170$ and $FB(3,74,8)=146$ as consequences of the general theorem. It also examines every library declaration and fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. See [the audit output](AXIOMS.txt) and [the journal](JOURNAL.md).

## Proof structure

1. [Valuation](BatchCodesEvenQ/Valuation.lean) proves the strict factorial inequality at the full list length. [Permanent](BatchCodesEvenQ/Permanent.lean) turns it into nonvanishing by grouping permutations on unused rows.
2. [Geometry](BatchCodesEvenQ/Geometry.lean), [Spectral](BatchCodesEvenQ/Spectral.lean) and [OrbitMatrix](BatchCodesEvenQ/OrbitMatrix.lean) diagonalize the signed orbit matrices over the integers.
3. [Polarization](BatchCodesEvenQ/Polarization.lean) uses inclusion-exclusion on request labels to extract the two permutations. [Serving](BatchCodesEvenQ/Serving.lean) converts them to disjoint singletons and pairs.
4. [LowerBound](BatchCodesEvenQ/LowerBound.lean) and [Minimum](BatchCodesEvenQ/Minimum.lean) finish the matrix minimization. [Classification](BatchCodesEvenQ/Classification.lean) gives the equality case and proves that every serving matrix has full rank for positive list size.

## Who did what

Tomasz Hoogendijk chose this problem from an AI-generated shortlist, directed the
project and decided to publish the result. OpenAI Codex found the proof, wrote the
Lean code and wrote this text. Claude (Anthropic) proposed the target while
scouting, with randomized computer tests and suggested approaches; Codex took a
different route, extending the paper's determinant method. Claude then checked the
statement against the papers and rebuilt the package independently.
