# lean-proofs

Machine-checked Lean 4 proofs of problems listed in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures),
and of open questions from recent arXiv papers.

## Proofs

| Problem | Result | Folder |
| --- | --- | --- |
| Proper hat guessing number of a complete graph minus an edge, [arXiv 2603.04909](https://arxiv.org/abs/2603.04909) Problem 7.4 (Adriaensen et al.) | For every n ≥ 3 the answer is **2n − 2** | [hat-guessing/](hat-guessing/) |

## Open questions from recent papers

| Paper | Result | Folder |
| --- | --- | --- |
| [arXiv 2612.19877](https://arxiv.org/abs/2612.19877) Conjecture 1 (Ma, Zhang, Du) | **Counterexample.** At p = 37 the binary double circulant cubic residue code has a codeword of weight 12, below the conjectured minimum distance 13 (a second one at p = 61: weight 14 < 21) | [cubic-residue-codes/](cubic-residue-codes/) |
| [arXiv 2612.12450](https://arxiv.org/abs/2612.12450) Question 1 (Cooper, Liming, Whitlatch) | **Yes.** Every finite forest is edge indifferent over F₃. With the paper's Proposition 4 (also formalized), a graph is edge indifferent over F₃ exactly when it is acyclic | [pressing-sequences/](pressing-sequences/) |

Both questions were posted in December 2026, and each answer is a short
argument or one small example. `#print axioms` reports only the three standard axioms.

## First Lean proofs of known results

These statements were already known to be true on paper. As far as we could
find, none had a Lean proof in formal-conjectures yet. They are not new mathematics.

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

This work is AI-generated. The proofs, the Lean code and the journals were
written by OpenAI Codex. For the two results from recent papers, the
counterexample at 37 and the switching argument for forests were first suggested
by Claude (Anthropic) while scouting; Codex then wrote the Lean proofs. I set the
goal, approved targets suggested by AI (Claude and ChatGPT), ran the prompts in
Codex and decided what to publish. Each result was compiled and checked
independently with Claude (Anthropic), including that the final theorem matches
the original statement exactly.

Files carrying the "Formal Conjectures Authors" header are derived from
formal-conjectures and remain under its Apache-2.0 licence.
