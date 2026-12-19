# lean-proofs

Machine-checked Lean 4 proofs of open problems listed in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

## Proofs

| Problem | Result | Folder |
| --- | --- | --- |
| Proper hat guessing number of a complete graph minus an edge, [arXiv 2603.04909](https://arxiv.org/abs/2603.04909) Problem 7.4 (Adriaensen et al.) | For every n ≥ 3 the answer is **2n − 2** | [hat-guessing/](hat-guessing/) |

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

This work is AI-generated. The proof, the Lean code and the journal were
written by OpenAI Codex. I chose the problem and directed the runs, and the
result was compiled and checked independently with Claude (Anthropic),
including that the final theorem matches the upstream statement exactly.

Files carrying the "Formal Conjectures Authors" header are derived from
formal-conjectures and remain under its Apache-2.0 licence.
