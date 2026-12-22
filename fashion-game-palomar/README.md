# The all-rebel fashion game with three actions and equal parts

With seven groups of fourteen people each, can everyone have at most 24 neighbours who make the same choice? **Yes. Reducing the limit to 23 is impossible.** The proof gives the exact limit for every positive number of equal groups and every positive group size.

## Game and result

A complete multipartite graph has $m$ parts of size $s$. Each person chooses one of three actions, called colours here. Their neighbours are all the people outside their part. A rebel gains one point for each neighbour of a different colour and loses one for each neighbour of the same colour.

A person's *defect* is their number of same-colour neighbours. Write $D(m,s)$ for the smallest possible worst defect over all assignments. The best score we can guarantee everyone simultaneously is $(m-1)s-2D(m,s)$. The theorem proves both that some assignment achieves this guarantee and that every assignment leaves someone at or below it.

| Number of parts | Optimal worst defect $D(m,s)$ |
| --- | --- |
| $1 ≤ m ≤ 3$ | $0$ |
| $m = 3r > 3$ | $(r-1)s$ |
| $m = 3r+1$, $r ≥ 1$ | $rs - δ^*$ |
| $m = 3r+2$, $r ≥ 1$ | $rs$ |

For the third row, start with a saving of zero. For each integer $1 ≤ δ ≤ rs$, put $c = ⌈δ/r⌉$. Take $δ^*$ to be the largest saving allowed by either rule, keeping zero when no positive saving works.

- $3δ + c < s$.
- $3δ + c = s$ and $c$ divides $δ$.

## Why D(7,14) = 24

Here $r = 2$. Saving 4 gives $c = 2$ and $3 · 4 + 2 = 14$. The saving works because 2 divides 4. Every saving of at least 5 would require $3δ + c ≥ 18$. Consequently $D(7,14) = 28 - 4 = 24$. Each player has 84 neighbours, so the best minimum score is $84 - 2 · 24 = 36$.

| Parts | Red per part | Green per part | Blue per part |
| --- | ---: | ---: | ---: |
| 1 to 3 | 12 | 0 | 2 |
| 4 to 6 | 0 | 12 | 2 |
| 7 | 0 | 0 | 14 |

Red and green each occur 36 times. A red or green player has 24 neighbours of the same colour. Blue occurs 26 times, so a blue player sees either 24 or 12 blue neighbours. This assignment attains the limit.

Divisibility matters. For seven parts of **eleven**, saving 3 hits equality with $c = 2$, but 2 does not divide 3. The best saving is 2. Lean checks the defect values 20, 21 and 24 at sizes 11, 12 and 14 in `Fashion.seven_parts`.

## Why the test works

Count the players of each colour in each part. If a colour has total count $M$ and an occupied cell of size $x$, a person in that cell sees $M-x$ neighbours of their colour. A defect limit $d$ thus forces $M ≤ d+x$. When $d = rs-δ$, summing over the occupied cells of a large colour sharpens its total bound to $d+s-c$. In a part containing two colours, their cell sizes sum to at most $s$. Applying the sharpened bound to every other colour gives the feasibility inequality.

At equality the remaining colour fills exactly $r+1$ parts, counting each part in which it occurs. Each of those parts contains either $s$ or $s-c$ players of that colour. Its shortfall from filling all those parts is $δ+c$, a multiple of $c$. This explains the divisibility condition. Conversely, `Fashion.plan` splits parts into blocks and `Fashion.build` realises those counts on the finite vertex set. The proof of realisation uses a noncomputable finite bijection.

## Scope and Lean files

- [Challenge.lean](Challenge.lean) fixes the definitions and the two theorem statements. Its two proof holes are intentional.
- [Solution.lean](Solution.lean) supplies the proofs via [Fashion.lean](Fashion.lean). `FashionRegistry.three_actions` establishes the complete table and utility guarantee.
- `FashionRegistry.saving_iff` works for any $k ≥ 3$ with $m+2 = k(r+1)$ and $r ≥ 1$. For $1 ≤ δ ≤ rs$, defect at most $rs-δ$ is possible exactly when $kδ+(k-2)c < s$ or equality holds and $c$ divides $δ$. It covers the third row when $k=3$.
- The model includes a harmless one-part case with no neighbours. It concerns ordinary assignments of one action to each player. Unequal parts, mixed population types, fractional assignments, equilibrium constraints and a complete formula for all larger $k$ lie outside the result.

The package pins Lean and Mathlib to 4.37.1. From this directory use `lake build` to build the modules and `lake comparator` for the separate comparison with [comparator.json](comparator.json).

## Prior work and credit

- [Yuki Goto and Yoshio Sano, *The fashion game on complete multipartite graphs*](https://arxiv.org/pdf/2612.25267v1#page=11), pp. 1–2 and Section 4, specify the game and give earlier cases and a fixed-action-count algorithm.
- [ElonSG, trureturing #45134](https://github.com/the-omega-institute/trureturing/pull/45134) and its [four-part account](https://www.trureturing.org/research/goto-sano-four-part-all-rebel/) already establish the three-action case $m=4$. Here $r=1$, so $c=δ$ and the rule becomes $4δ ≤ s$, giving $D(4,s) = ⌈3s/4⌉$. This project builds on that work's count table, support bounds and construction with a shared colour.
- [Jun Lan and Wensong Lin, *On t-relaxed coloring of complete multi-partite graphs*](https://arxiv.org/pdf/2106.07398#page=4), Lemma 2.1, give the one-colour support bound used in the argument. For a colour in $h ≥ 2$ parts, its total is at most $d + ⌊d/(h-1)⌋$.
- [Wayne Goddard and Honghai Xu, *Colorings with Fractional Defect*](https://arxiv.org/pdf/1702.01442v2#page=8), Conjecture 2, proposed a formula for general colour counts. The earlier four-part case already yields counterexamples. The table above gives the exact optimum for three colours and equal part sizes.

Goto and Sano describe the previously known cases. The [four-part result](https://github.com/the-omega-institute/trureturing/pull/45134) preceded this proof. As far as I know, the exact three-action formula for every number of equal parts is new.

Tomasz Hoogendijk directed the project. OpenAI Codex developed the Lean proof from an AI-generated mathematical draft and prepared this package. A separate Codex review and Claude Code review examined the original result. Claude checked the correspondence to the supplied target and boundary cases by reading the files. See [formalization.yaml](formalization.yaml) for scope and review limits.
