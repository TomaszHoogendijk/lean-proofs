# Claim check · Erdős 216

**2026-12-19, 02:11–02:12 UTC** · [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/a951c5bc9fcfe19d16594949ef1fd3ee9ab6de6e/FormalConjectures/ErdosProblems/216.lean)

The command `gh api -X GET search/issues -f q='repo:google-deepmind/formal-conjectures is:pr "erdos_216.variants.g4"'`
requested login. I ran the same searches directly through the public
endpoint for all PR states. The first six rows below had complete
results. I used the GitHub connector to repeat the path query after
a local output filename containing a slash failed, and to search two
additional phrases.

```sh
curl -fsSG https://api.github.com/search/issues \
  --data-urlencode "q=repo:google-deepmind/formal-conjectures is:pr $term" \
  --data-urlencode 'per_page=100'
```

| Search term (quotes included) | Hits | PRs about this problem |
| --- | ---: | --- |
| `"erdos_216.variants.g4"` | 0 | None |
| `"216.lean"` | 2 | #6775 |
| `216` | 11 | #6775 |
| `"erdos_216"` | 1 | #6775 |
| `"HasEmptyConvexNGon"` | 1 | #6775 |
| `"empty convex quadrilateral"` | 0 | None |
| `"ErdosProblems/216"` | 1 | #6775 |
| `"variants.g4"` | 0 | None |
| `"empty quadrilateral"` | 0 | None |

I inspected the patch for [#6775](https://github.com/google-deepmind/formal-conjectures/pull/6775).
It introduced the problem with a placeholder at the requested theorem.

**Decision.** Proceed. These searches found no proof PR for the variant.
