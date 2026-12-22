# Registry layout for the hat guessing proof

This folder is the same Lean proof as [../hat-guessing](../hat-guessing), arranged for the
[Palomar registry](https://palomar-registry.org/) and ported to Lean 4.37.1.

- [Challenge.lean](Challenge.lean): the statement only. Definitions and theorem are copied
  verbatim from formal-conjectures at commit `a951c5b`, importing only Mathlib.
- [Solution.lean](Solution.lean): the same declarations with the answer `fun n => 2 * n - 2`
  and the proof. The supporting lemmas are in [HatGuessing/](HatGuessing).
- [comparator.json](comparator.json): the declarations compared.
- [formalization.yaml](formalization.yaml): sources, authorship and how the proof was produced.

To check it:

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The result itself was known: written proofs dated 9 and 14 December 2026 came first. They are
listed under `sources` in `formalization.yaml`. As far as I know, this is the first complete
Lean proof of the statement.

I chose the problem, directed the work and decided to publish it. An AI agent (OpenAI Codex)
developed the argument and wrote the proof, which was independently recompiled and reviewed
with Claude. See `formalization.yaml` for the full account.
