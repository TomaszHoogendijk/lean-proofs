# Claim check · Erdős 782

**2026-12-19, 01:56–01:58 UTC** · [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/a951c5bc9fcfe19d16594949ef1fd3ee9ab6de6e/FormalConjectures/ErdosProblems/782.lean)

I searched open and closed PRs. The local GitHub CLI requested login for
`gh api -X GET search/issues -f q='repo:google-deepmind/formal-conjectures is:pr "no_four_term_ap"'`.
I queried the same public endpoint directly with curl and cross-checked
the PRs and patches with the GitHub connector. Reproduce each query with

```sh
curl -fsSG https://api.github.com/search/issues \
  --data-urlencode "q=repo:google-deepmind/formal-conjectures is:pr $term" \
  --data-urlencode 'per_page=100'
```

| Search term (quotes included) | Hits | Relevance to this target |
| --- | ---: | --- |
| `"no_four_term_ap"` | 0 | Exact theorem suffix |
| `"782.lean"` | 1 | #8105 |
| `782` | 3 | #8105, #7609, #6805 |
| `"erdos_782"` | 3 | Same three |
| `"four squares"` | 16 | Only #7609 about this variant |

I inspected the three matching patches. [#8105](https://github.com/google-deepmind/formal-conjectures/pull/8105)
links a solution to part (i) about arbitrarily long quasi-progressions.
[#7609](https://github.com/google-deepmind/formal-conjectures/pull/7609)
introduced the variant as a statement with a placeholder.
[#6805](https://github.com/google-deepmind/formal-conjectures/pull/6805)
concerned parts (i) and (ii).

**Decision.** Proceed. These searches found no proof PR for the specified
variant. A search of the pinned Mathlib source for squares in arithmetic
progression and the suggested quartic found no direct theorem. Lagrange's
sum of four squares is a different result.
