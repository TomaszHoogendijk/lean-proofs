# Open check · 19 December 2026, 01:50–01:54 UTC

I found no solution or active claim to **all** of Problem 7.4 in the following
sources. This is a timed search, not a certificate of novelty.

## Upstream

[The question at a951c5b](https://github.com/google-deepmind/formal-conjectures/blob/a951c5bc9fcfe19d16594949ef1fd3ee9ab6de6e/FormalConjectures/Arxiv/2603.04909/ProperHatGuessing.lean)
has a missing answer and proof. This was the HEAD advertised by the remote,
dated 2026-12-18 22:28:04 UTC. I cloned it and detached at that SHA.

I searched with the public GitHub [REST endpoint](https://api.github.com/search/issues?q=repo%3Agoogle-deepmind%2Fformal-conjectures%20%222603.04909%22)
and cross-checked with GitHub's issue and PR searches.
Every query had the prefix `repo:google-deepmind/formal-conjectures`, all states.

| Quoted term | Hits |
| --- | --- |
| ProperHatGuessing | 10779 |
| ProperHatGuessing.lean | 10779 |
| 2603.04909 | 10779, 9866, 9867 |
| hat guessing | 10778, 10779, 9866, 9867 |
| properHatGuessingNumber_completeGraphMinusEdge | none |

[9866](https://github.com/google-deepmind/formal-conjectures/issues/9866) and
[9867](https://github.com/google-deepmind/formal-conjectures/pull/9867) added
the open statement. [10778](https://github.com/google-deepmind/formal-conjectures/issues/10778)
and [10779](https://github.com/google-deepmind/formal-conjectures/pull/10779)
concern the ordinary game on complete bipartite graphs. The latter cites the file as a model.

## Palomar

The [full search API](https://data.palomar-registry.org/api/v1/results?q=hat%20guessing)
returned revision 3041, 3,095 results overall. Both “hat guessing” and
“hat-guessing” found only [one affine obstruction](https://palomar-registry.org/entry?id=PALOMAR-2026-09-20-000013&version=1)
on complete bipartite graphs. The theorem identifier and 2603.04909 found zero
entries. All four queries ended without a next cursor.

## Citations and related claims

I used [OpenAlex](https://api.openalex.org/works?filter=cites:W7134046615),
[Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2603.04909?fields=title,citations.title,citations.externalIds),
arXiv full-text search, the paper title and variations of “proper hat guessing minus an edge”.
The two citation indexes agreed on the first two papers. OpenAlex also listed the third.

* [2607.25274](https://arxiv.org/abs/2607.25274) treats book graphs with two spine vertices.
  The family here has two pages and arbitrarily many spine vertices.
* [2610.04124](https://arxiv.org/abs/2610.04124) gives a general upper bound in terms of
  order and maximum degree. Its stated results do not give the needed lower bound.
* [Zenodo 24736890](https://doi.org/10.5281/zenodo.24736890) treats private task assignments
  with communication.

The [source paper, version 4](https://arxiv.org/html/2603.04909v4) already treats orders 3 and 4.
[Protti's repository](https://github.com/matthewprotti/proper-hat-guessing-k5-minus-e),
[MathWorld](https://mathworld.wolfram.com/ProperHatGuessingNumber.html) and the
[aiXiv problem page](https://aixiv.online/problems/proper-hat-guessing-number-of-k-n-e)
report finite strategies up to order 8 with values 8, 10, 12, 14 for orders 5–8.
The repository explains the idea of matching the residual colourings to clique
views after choosing the two endpoint rules. I did not independently verify those
four certificates. None of these sources claims a solution of the full family.
