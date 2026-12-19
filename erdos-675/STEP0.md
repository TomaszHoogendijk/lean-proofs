# Claim check · Erdős 675

**2026-12-19, 02:04–02:05 UTC** · [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/a951c5bc9fcfe19d16594949ef1fd3ee9ab6de6e/FormalConjectures/ErdosProblems/675.lean)

I ran `gh api -X GET search/issues -f q='repo:google-deepmind/formal-conjectures is:pr "erdos_675.variants.squarefree"'`.
The CLI requested login. I sent each query to the same public endpoint
with curl. All six responses reported complete results. Both open and
closed PRs were eligible.

```sh
curl -fsSG https://api.github.com/search/issues \
  --data-urlencode "q=repo:google-deepmind/formal-conjectures is:pr $term" \
  --data-urlencode 'per_page=100'
```

| Search term (quotes included) | Hits | PRs about this problem |
| --- | ---: | --- |
| `"erdos_675.variants.squarefree"` | 0 | None |
| `"675.lean"` | 4 | #8719, #8267, #7700 |
| `675` | 10 | #8719, #8267, #8195, #6822, #7700 |
| `"erdos_675"` | 4 | #8719, #8267, #8195, #7700 |
| `"HasTranslationProperty"` | 1 | #6822 |
| `"squarefree" "translation"` | 3 | #6822 |

I inspected the five relevant diffs through the GitHub connector.
[#6822](https://github.com/google-deepmind/formal-conjectures/pull/6822)
introduced the squarefree variant as a placeholder.
[#7700](https://github.com/google-deepmind/formal-conjectures/pull/7700)
verified only the minimum shift at n=3.
[#8719](https://github.com/google-deepmind/formal-conjectures/pull/8719)
addressed part (ii), and
[#8267](https://github.com/google-deepmind/formal-conjectures/pull/8267)
and [#8195](https://github.com/google-deepmind/formal-conjectures/pull/8195)
concerned sums of two squares.

**Decision.** Proceed. These searches found no proof PR for the general
squarefree translation variant.
