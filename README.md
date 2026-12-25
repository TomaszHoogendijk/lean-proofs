# lean-proofs

I'm Tomasz Hoogendijk. I designed and run the AI research process behind these
Lean 4 proofs. The questions come from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures),
recent arXiv papers and
[Tao's list of optimization constants](https://teorth.github.io/optimizationproblems/).

[Palomar](https://palomar-registry.org), a public proof registry, lists six
proofs: [hat guessing](hat-guessing/) here, and five in
[palomar-proofs](https://github.com/TomaszHoogendijk/palomar-proofs). Three of those are the
improved bounds from the next section,
[sums and differences of one set](https://github.com/TomaszHoogendijk/palomar-proofs/tree/main/freiman-pigarev-palomar),
[the reverse direction](https://github.com/TomaszHoogendijk/palomar-proofs/tree/main/freiman-pigarev-reverse-palomar) and
[the four-slope constant](https://github.com/TomaszHoogendijk/palomar-proofs/tree/main/katz-tao-four-slopes-palomar).
The other two are [Litt's game](https://github.com/TomaszHoogendijk/palomar-proofs/tree/main/litt-game-palomar) and
[the fashion game](https://github.com/TomaszHoogendijk/palomar-proofs/tree/main/fashion-game-palomar).
As far as I know, the last two are new results.

## Improved bounds

These four proofs are from 23 December 2026. The first three lower exponents that
had stood since 1973 and 1999. The fourth lowers the best known exponent for the
arithmetic Kakeya problem of Katz and Tao. Lean checks all four bounds in full. No
human mathematician has checked them yet.

| Problem | Result | Folder |
| --- | --- | --- |
| Sums and differences of one set, constant [3e](https://teorth.github.io/optimizationproblems/constants/3e.html) in Tao's list | For every finite set $A$ with at least two elements in an abelian group, $\lvert A-A\rvert\le\lvert A+A\rvert^{4/3-1/912}$. The exponent 4/3 is due to Freiman and Pigarev (1973). As far as I know, this result is new | [freiman-pigarev/](freiman-pigarev/) |
| Sums and differences of one set, the reverse direction, noted on the page of constant [3e](https://teorth.github.io/optimizationproblems/constants/3e.html) in Tao's list | For every finite set $A$ with at least two elements in an abelian group, $\lvert A+A\rvert\le\lvert A-A\rvert^{4/3-106/66495}$. The exponent 4/3 is due to Freiman and Pigarev (1973). As far as I know, this result is new | [freiman-pigarev-reverse/](freiman-pigarev-reverse/) |
| Four-slope Katz–Tao sum–difference constant, constant [3c](https://teorth.github.io/optimizationproblems/constants/3c.html) in Tao's list | $\lvert A\stackrel{E}{-}B\rvert\le\max(\lvert A\rvert,\lvert B\rvert,\lvert A\stackrel{E}{+}B\rvert,\lvert A\stackrel{E}{+}2B\rvert)^{391/224}$ for every set of pairs $E\subseteq A\times B$ in an abelian group, so $C_{3c}\le391/224\lt 7/4$. The exponent 7/4 is due to Katz and Tao (1999). As far as I know, this result is new | [katz-tao-four-slopes/](katz-tao-four-slopes/) |
| Arithmetic Kakeya problem of Katz and Tao (2002) | For a fixed finite set $V$ of integer directions, none parallel to $(1,-1)$, and every finite set $G$ of integer pairs, $\lvert\lbrace a-b:(a,b)\in G\rbrace\rvert\le\max_{v\in V}\lvert\lbrace v_1a+v_2b:(a,b)\in G\rbrace\rvert^{1.6722837}$. The exponent 1.67513 is due to Katz and Tao (2002), and Yu Masumoto reached 1.67244 in December 2026. As far as I know, this result is new | [arithmetic-kakeya/](arithmetic-kakeya/) |

`#print axioms` reports only the three standard axioms for all four.

## Proofs

| Problem | Result | Folder |
| --- | --- | --- |
| Proper hat guessing number of a complete graph minus an edge, [arXiv 2603.04909](https://arxiv.org/abs/2603.04909) Problem 7.4 (Adriaensen et al.) | For every n ≥ 3 the answer is **2n − 2**. As far as I know, the first complete Lean proof of the Formal Conjectures statement (public 19 December 2026). It is not the first proof. Written proofs came earlier: an AI-agent proof in [FlareZ123/sniper](https://github.com/FlareZ123/sniper) (9 December, Lean only partial) and [Zixuan He's paper](https://worldresearchstate.com/research/papers/WRS-P009715/v/1/) (14 December, no Lean) | [hat-guessing/](hat-guessing/) |

## Lean proofs of recently answered questions

Each of these questions was answered by someone else before we finished, so
these are independent Lean proofs, not first solutions. Prior work is credited
in each row and in each folder.

| Paper | Result | Prior work | Folder |
| --- | --- | --- | --- |
| [arXiv 2612.19877](https://arxiv.org/abs/2612.19877) Conjecture 1 (Ma, Zhang, Du) | **Counterexample.** At p = 37 the binary double circulant cubic residue code has a codeword of weight 12, below the conjectured minimum distance 13 (a second one at p = 61: weight 14 < 21) | Same p = 37 counterexample in Lean by the-omega-institute/trureturing ([#44931](https://github.com/the-omega-institute/trureturing/pull/44931), merged 16 December 2026) and by lean4human | [cubic-residue-codes/](cubic-residue-codes/) |
| [arXiv 2612.12450](https://arxiv.org/abs/2612.12450) Question 1 (Cooper, Liming, Whitlatch) | **Yes.** Every finite forest is edge indifferent over F₃. With the paper's Proposition 4 (also formalized), a graph is edge indifferent over F₃ exactly when it is acyclic | Same switching argument on paper by Scott Schubr, [Zenodo](https://doi.org/10.5281/zenodo.25029164), 9 December 2026; written proof for forests by [Zixuan He](https://worldresearchstate.com/research/papers/WRS-P008053/v/1/), 12 December; Lean proof by [Matthew Eucaristo](https://github.com/Matthew-Eucaristo/f3-forest-edge-indifference/commit/98ad9a27b87ff3a4395154af5b0c5c095691c0ac), 14 December | [pressing-sequences/](pressing-sequences/) |
| [arXiv 2612.02794](https://arxiv.org/abs/2612.02794) Problem 8.4 (Schmidt, Tura) | **Yes, with the exact maximum.** A connected threshold graph on n vertices has at most ⌊(n+4)/6⌋ positive distance eigenvalues, and this is attained for every n ≥ 1 | Upper bound in Lean by the-omega-institute/trureturing ([#39111](https://github.com/the-omega-institute/trureturing/pull/39111), 3 December 2026) and on paper by [Zixuan He](https://worldresearchstate.com/research/papers/WRS-P003830/v/1/), 5 December. This project adds a Lean proof that the maximum is attained for every n. As far as I know, the short proof and its extension to other matrices are new | [threshold-distance/](threshold-distance/) |
| [arXiv 2611.34382](https://arxiv.org/abs/2611.34382) §5, Open Problem 3.13 of [arXiv 2508.02586](https://arxiv.org/abs/2508.02586) (Kılıç, Ravagnani, Salizzoni) | **FB(s, N+1, q) = 2N for every prime power q > 2**, including the even orders that were left open. | Written proof by Yongxian Zhang, [Zenodo](https://zenodo.org/records/24615133), 28 November 2026; Lean proof by [the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing) (merged 19 December 2026). Zhang's proof already describes all optimal matrices. This project proves that description in Lean, in both directions | [batch-codes-even-q/](batch-codes-even-q/) |

`#print axioms` reports only the three standard axioms for all four.

## Lean proofs of known results

These statements were already known to be true on paper. None had a Lean proof
in formal-conjectures when we started, but Lean proofs of the 782 and 675
variants already existed in [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) (November 2026). They are not new mathematics.

| Erdős problem | Statement proved | Folder |
| --- | --- | --- |
| [#782](https://www.erdosproblems.com/782) | `erdos_782.variants.no_four_term_ap`: no four distinct squares form an arithmetic progression (Fermat) | [erdos-782/](erdos-782/) |
| [#675](https://www.erdosproblems.com/675) | `erdos_675.variants.squarefree`: a remark on simultaneous shifts of squarefree numbers | [erdos-675/](erdos-675/) |
| [#216](https://www.erdosproblems.com/216) | `erdos_216.variants.g4`: g(4) = 5, five points in general position contain an empty convex quadrilateral | [erdos-216/](erdos-216/) |

Each statement is the upstream one at commit `a951c5b`, with the same type, and
`#print axioms` reports only the three standard axioms.

The Lean statement is the one in formal-conjectures at commit
[`a951c5b`](https://github.com/google-deepmind/formal-conjectures/blob/a951c5bc9fcfe19d16594949ef1fd3ee9ab6de6e/FormalConjectures/Arxiv/2603.04909/ProperHatGuessing.lean)
(`Arxiv.«2603.04909».properHatGuessingNumber_completeGraphMinusEdge`), unchanged
apart from filling in the answer and the proof. The whole proof is also in
[one Lean file](hat-guessing/standalone/FormalConjectures/Arxiv/2603.04909/ProperHatGuessing.lean).
`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`
(no `sorry`, no `native_decide`). Build instructions are in
[hat-guessing/README.md](hat-guessing/README.md), and the discovery process is in
[hat-guessing/JOURNAL.md](hat-guessing/JOURNAL.md).

## Who did what

I designed the process, chose which problems to pursue, decided when to redirect
or stop a run and chose what to publish. Each Lean statement is also checked
against its source, because a valid proof can still answer the wrong question.
Claude and ChatGPT helped shortlist problems. Codex developed most arguments and
wrote most Lean proofs. For the four improved bounds, ChatGPT found the proofs and
Claude wrote the Lean proofs. The page of each project names further contributions
and checks.

Files carrying the "Formal Conjectures Authors" header are derived from
formal-conjectures and remain under its Apache-2.0 licence.
