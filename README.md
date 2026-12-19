# lean-proofs

Machine-checked Lean 4 proofs of problems listed in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures),
and of open questions from recent arXiv papers.

## Proofs

| Problem | Result | Folder |
| --- | --- | --- |
| Proper hat guessing number of a complete graph minus an edge, [arXiv 2603.04909](https://arxiv.org/abs/2603.04909) Problem 7.4 (Adriaensen et al.) | For every n ≥ 3 the answer is **2n − 2**. As far as we know, the first complete end-to-end Lean proof of the official formal-conjectures statement (public 19 December 2026). Written proofs appeared shortly before: an AI-agent proof in [FlareZ123/sniper](https://github.com/FlareZ123/sniper) (9 December, Lean only partial) and a paper by Zixuan He on Zenodo (14 December, no Lean) | [hat-guessing/](hat-guessing/) |

## Lean proofs of recently answered questions

Each of these questions was answered by someone else before we finished, so
these are independent Lean proofs, not first solutions. Prior work is credited
in each row and in each folder.

| Paper | Result | Prior work | Folder |
| --- | --- | --- | --- |
| [arXiv 2612.19877](https://arxiv.org/abs/2612.19877) Conjecture 1 (Ma, Zhang, Du) | **Counterexample.** At p = 37 the binary double circulant cubic residue code has a codeword of weight 12, below the conjectured minimum distance 13 (a second one at p = 61: weight 14 < 21) | Same p = 37 counterexample in Lean by [the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing) and lean4human, 18 December 2026 | [cubic-residue-codes/](cubic-residue-codes/) |
| [arXiv 2612.12450](https://arxiv.org/abs/2612.12450) Question 1 (Cooper, Liming, Whitlatch) | **Yes.** Every finite forest is edge indifferent over F₃. With the paper's Proposition 4 (also formalized), a graph is edge indifferent over F₃ exactly when it is acyclic | Same switching argument on paper by Scott Schubr, [Zenodo](https://doi.org/10.5281/zenodo.25029164), 9 December 2026 | [pressing-sequences/](pressing-sequences/) |
| [arXiv 2612.02794](https://arxiv.org/abs/2612.02794) Problem 8.4 (Schmidt, Tura) | **Yes, with the exact maximum.** A connected threshold graph on n vertices has at most ⌊(n+4)/6⌋ positive distance eigenvalues, and this is attained for every n ≥ 1 | Upper bound in Lean by [the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing) (PR #39111, 3 December 2026). Ours adds a Lean proof that the maximum is attained for every n | [threshold-distance/](threshold-distance/) |
| [arXiv 2611.34382](https://arxiv.org/abs/2611.34382) §5, Open Problem 3.13 of [arXiv 2508.02586](https://arxiv.org/abs/2508.02586) (Kılıç, Ravagnani, Salizzoni) | **FB(s, N+1, q) = 2N for every prime power q > 2**, including the even orders that were left open. | Written proof by Yongxian Zhang, [Zenodo](https://zenodo.org/records/24615133), 28 November 2026; Lean proof by [the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing) (merged 19 December 2026). Ours also classifies all optimal matrices | [batch-codes-even-q/](batch-codes-even-q/) |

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

## AI assistance

I ran this as an experiment: can today's AI resolve genuine open research
questions? I set the direction and quality bar, chose which problems to pursue,
and had different AI systems check each other. Claude and ChatGPT shortlisted
problems, OpenAI Codex wrote machine-checked Lean proofs, and Claude verified
them independently, supplying the key idea in two cases. Result: as far as we know, the first
complete Lean proof of a problem left open in a 2026 paper (hat guessing),
plus independent Lean proofs of four recent questions that others had
answered first. The mathematics is the AI's; the orchestration is mine.

Files carrying the "Formal Conjectures Authors" header are derived from
formal-conjectures and remain under its Apache-2.0 licence.
