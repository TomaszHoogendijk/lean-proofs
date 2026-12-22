# The number of lead reversals in Litt’s game is unbounded, even for one fixed three-letter law

Choose two words of the same length and the same probability. Draw letters independently from a fixed distribution. Count how often each word appears in **the same text**, including overlapping occurrences. Before seeing the text, which word is more likely to finish ahead?

The answer can depend on when you stop. If A is more likely to win at 21 letters, B at 22 and A again at 23, that is two reversals. These are comparisons of winning probabilities across games of different lengths. A tie at 22 would give zero reversals across those two steps.

**One set of letter probabilities works for arbitrarily many reversals.** Ask for ten, a hundred or any finite number. One can choose a suitable pair of anagrams over the same three letters, without changing those probabilities. The words and their length can change with the request. The proof of the common law is nonconstructive and gives no numerical triple.

## What the three theorems say

For distinct words A and B of length ℓ, both with the same probability and different weighted proper self-overlap profiles, let D(n) be the probability that B wins outright minus the probability that A wins outright after n letters. Count horizons 1 ≤ n < 2ℓ with D(n−1)D(n) < 0. Every letter has strictly positive probability.

| Theorem | Guarantee | What varies |
| --- | --- | --- |
| `Litt.fixed_three` | One distribution on three letters works for every requested number r of reversals. | The words are anagrams and their length can depend on r. |
| `Litt.rational_all` | For every ℓ ≥ 3, at least ⌊log₂(ℓ + 1)⌋ − 2 reversals are possible. | The finite alphabet, rational probabilities and words can depend on ℓ. |
| `Litt.rational_unbounded` | For r ≥ 0, length 2^(r+2) − 1 suffices for at least r reversals. | This is an explicit choice of length for the rational family. |

For instance, length 31 gives at least three reversals by the rational construction. The logarithmic estimate belongs to this varying-law family. The fixed three-letter theorem gives no rate. Neither construction gives the maximum at any fixed length or a single pair that keeps reversing forever.

## How the proof works

1. [Count overlaps](LittPilot.lean). The constructed words cannot both appear before twice their length, and each can occur at most twice in this range. Equal word probabilities cancel the contribution from individual matches. The difference comes from how the words can overlap with themselves.
2. [Vary the law](Rational.lean). Repeat a shorter block on either side of a fresh marker. This creates a controlled list of overlaps. Set rational letter probabilities to make the probability lead change sign at selected steps. Padding gives a construction for every length from three onwards. See [Shape](Shape.lean) and [Law](Law.lean).
3. [Fix the law](Fixed.lean). Use probabilities proportional to exp(x), exp(1) and 1. Extend the words so a small change in x can add one sign change while preserving the previous strict inequalities. For every finite target the successful parameters form a dense open set. The Baire category theorem gives one x in all these sets. A final [extension](Close.lean) makes the words anagrams.

## Prior work

[Vaios Laschos’s paper](https://arxiv.org/pdf/2612.29309v1#page=25) motivates this investigation. Multiple reversals were already known. [Version 2 of the paper, Theorem 36](https://arxiv.org/pdf/2612.29309v2#page=28), bounds the number for each fixed word length. Remark 39 leaves the maximum by length unknown. The result here proves unboundedness as length varies.

- [Laschos’s six-change example](https://github.com/artnoage/litts-game-lean/blob/1eddaa800e0b31ff08e4342a7708b71ef774408e/lead-changes/exact-six-changes.md) skips tied horizons. Here both adjacent horizons must have strict opposite leads.
- [The Omega Institute’s trureturing #45386](https://github.com/the-omega-institute/trureturing/pull/45386) gives two changes. See also [the two-hit argument](https://github.com/the-omega-institute/trureturing/issues/45379) and [an earlier Lean example](https://github.com/Matthew-Eucaristo/math-problems/tree/aa196d1edd86b79f789ccf2aa7b27e76c8819ae0/problems/litt-two-reversals).
- [Andrew Caleshu’s research note](https://github.com/Caleshu/math-conjectures/blob/b103f58da59de4d7b1bf24ad7ff33af1843b0851/ResearchNotes/LittGameReversals/full-paper.tex) reports a finite bound for each fixed word length. This is complementary. A bound that depends on the length can grow without limit. The proofs here do not rely on that bound.
- The rational construction uses [classical Zimin recursion](https://arxiv.org/pdf/1510.03917#page=3).

Previous examples gave finitely many lead changes. Here the number is unbounded as word length varies, even with one fixed three-letter distribution. As far as I know, this result is new.

## Formalization and credits

[Challenge.lean](Challenge.lean) states all three results with deliberate proof placeholders. It imports only Mathlib. [Solution.lean](Solution.lean) contains the proofs using ten supporting modules. The game definitions come from [Statement.lean](https://github.com/artnoage/litts-game-lean/blob/1eddaa800e0b31ff08e4342a7708b71ef774408e/Litt/Statement.lean) and [Laws.lean](https://github.com/artnoage/litts-game-lean/blob/1eddaa800e0b31ff08e4342a7708b71ef774408e/Litt/Laws.lean) at revision `1eddaa8`. The package uses narrower imports and the Lean module system. The [licence](LICENSE) is Apache-2.0.

Tomasz Hoogendijk selected the problem and directed the work. OpenAI Codex developed the mathematical arguments, Lean proofs and package. A fresh Codex review and a separate Claude reading covered the earlier development. The package pins Lean and Mathlib 4.37.1. No independent human review or official Comparator verdict is claimed. See [formalization.yaml](formalization.yaml) and [comparator.json](comparator.json).
