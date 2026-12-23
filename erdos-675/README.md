> **AI disclosure:** the proof, the Lean code and this text were written by an AI (OpenAI Codex). "I"/"we" in the text refers to the AI. Tomasz Hoogendijk chose this problem from an AI-generated shortlist, directed the project and decided to publish the result. Claude (Anthropic) checked that the theorem matches the upstream statement and compiled it. This is a Lean proof of a known result listed under Erdős #675, not a solution of an open problem. An earlier Lean proof exists in [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) (November 2026).

# Erdős 675 · A simultaneous shift for the squarefree numbers

[Problem and exact statement](https://github.com/google-deepmind/formal-conjectures/blob/a951c5bc9fcfe19d16594949ef1fd3ee9ab6de6e/FormalConjectures/ErdosProblems/675.lean) · [claim check](STEP0.md) · [learning journal](JOURNAL.md)

## Checking the proof

[The finite sieve](Erdos675/Sieve.lean) proves `exists_multiplier`.
[The final theorem](Erdos675.lean) applies it to the original predicates
imported from the problem file. The imported module already declares the
target, so this version adds `.proof` to the name. Its type is unchanged.

With Lean 4.34.1, from this folder run

```sh
lake exe cache get
lake --wfail build Erdos675
python3 check_exact.py
lake env leanchecker -v Erdos675
```

[The second check](check_exact.py) also checks the exact original name.
It reads the two definitions directly from the pinned file, compares the
theorem header byte for byte after dropping the suffix, then sends the
definitions and proof to Lean in isolation. It leaves the dependency
untouched. Both checks use formal-conjectures commit
`a951c5bc9fcfe19d16594949ef1fd3ee9ab6de6e`. See [the axiom reports](AXIOMS.txt).
No `native_decide` is used.

## Explicit bound

For any natural number $n$, put

$$Y=2n+1,\quad M=\prod_{p\text{ prime},\ p\le Y}p^2,\quad B=MY+n,\quad X=YB.$$

There is a multiplier $1\le s\le X$ for which $t=Ms$ works. In
particular $1\le t\le MY(MY+n)$. This is an existence bound, with no
claim of optimality.

## Proof

**Small primes.** Every prime $p\le Y$ has $p^2\mid M$. For any
multiplier $s$, the numbers $a$ and $a+Ms$ therefore have the same
remainder modulo $p^2$. Also, if $1\le a\le n$ and a prime square divides
$a$, its prime is at most $a\le n\le Y$. Thus every original failure of
squarefreeness persists.

**How far to look.** Since the empty product is 1 and every factor is
positive, $M\ge 1$ and $B\ge Y\ge 1$. For a candidate $s$ and a position
$1\le a\le n$ we have

$$0\lt a+Ms\le n+MX=n+MYB\le nB+MYB=B^2.$$

Consequently any prime $q>Y$ whose square divides such a value satisfies
$q\le B$. The positivity on the left matters because every prime square
divides zero.

**One position and one prime.** Call a candidate bad for $(a,q)$ when
$q^2\mid a+Ms$. Since $q>Y$, no prime factor of $M$ equals $q$, so
$M$ is coprime to $q^2$. If two candidates are bad for this pair,
subtracting the congruences and cancelling $M$ shows that they have the
same remainder modulo $q^2$. They are therefore distinguished by the
quotient on division by $q^2$. That quotient ranges from 0 to
$\lfloor X/q^2\rfloor$, giving at most $\lfloor X/q^2\rfloor+1$ bad
candidates. This bound also works when $q^2>X$. We count zero candidates
for a composite index.

**Sum using only integer arithmetic.** For $k\ge 1$, let
$u=\lfloor X/(k+1)^2\rfloor$ and $v=\lfloor X/(k+1)\rfloor$. Then
$uk(k+1)\le u(k+1)^2\le X$, so $uk\le v$. Hence
$(u+v)k\le v+vk\le X$. This proves

$$
\left\lfloor\frac{X}{(k+1)^2}\right\rfloor
+\left\lfloor\frac{X}{k+1}\right\rfloor
\le \left\lfloor\frac{X}{k}\right\rfloor .
$$

Add the inequalities for $Y\le k<B$. The intermediate terms cancel,
leaving a sum of the square-denominator terms at most
$\lfloor X/Y\rfloor=B$. The extra 1 for each index contributes
$B-Y\le B$. Thus at most $2B$ candidates are bad at any one position.

**Choose a surviving shift.** Counting a union by the sum of its sizes
over all $n$ positions gives at most $2nB$ bad multipliers. This is
strictly less than $(2n+1)B=X$. Some multiplier from 1 to $X$ survives.
It creates no large prime-square divisor anywhere in the interval.
Together with the small-prime equivalence, this proves both directions
of the required translation property.

### Checks on the argument

- For $n=0$, the parameters are all 1. The shift 1 is positive and the
  interval of positions is empty.
- A single multiplier might fail at several positions. Multiple counting
  enlarges the upper bound and does not require independence.
- Omitting the extra 1 would give a false estimate for a short interval.
  With $M=4$, $a=1$, $q=3$, $X=2$, the multiplier 2 gives 9 although
  $\lfloor 2/9\rfloor=0$.
- The upper endpoint $q=B$ is included by using $q=k+1$ with $k<B$.
