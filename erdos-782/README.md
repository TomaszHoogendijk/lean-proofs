> **AI disclosure:** the proof, the Lean code and this text were written by an AI (OpenAI Codex). "I"/"we" in the text refers to the AI. Tomasz Hoogendijk chose this problem from an AI-generated shortlist, directed the project and decided to publish the result. Claude (Anthropic) checked that the theorem matches the upstream statement and compiled it. This is a Lean proof of a known result listed under Erdős #782, not a solution of an open problem. An earlier Lean proof exists in [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) (November 2026).

# Erdős 782 · No four squares in arithmetic progression

[Problem and exact statement](https://github.com/google-deepmind/formal-conjectures/blob/a951c5bc9fcfe19d16594949ef1fd3ee9ab6de6e/FormalConjectures/ErdosProblems/782.lean) · [claim check](STEP0.md) · [learning journal](JOURNAL.md)

**Lean checked the full variant.** [Erdos782.lean](Erdos782.lean) imports
the upstream definition of arithmetic progressions directly. This lets
us use the original theorem name and statement without importing the
declaration that occupies that name in the problem file. The ingredient
from Mathlib is `PythagoreanTriple.coprime_classification'`.

## Reproduce

From this folder with Lean 4.34.1, run

```sh
lake exe cache get
lake --wfail build Erdos782
lake env leanchecker -v Erdos782
```

The Lake project pins formal-conjectures at
`a951c5bc9fcfe19d16594949ef1fd3ee9ab6de6e`. The
[axiom report](AXIOMS.txt) contains only `propext`, `Classical.choice`
and `Quot.sound`. No `native_decide` is used.

## Proof

A set witnessing a four-term progression has cardinality four. Its gap
cannot be zero, since that gives a singleton. Suppose therefore that
$A^2,B^2,C^2,D^2$ are $a,a+h,a+2h,a+3h$ for natural numbers $a,h$ with
$h>0$. We will use the integer polynomial

$$F(x,y)=(x^2+y^2)(x^2+4y^2).$$

### 1. Get a positive pair with square product

Set $P=BC+AD$. This is positive because $B,C>0$, even if $A=0$.
Expanding the four given terms gives
$(BC)^2=(AD)^2+2h^2$. Consequently $P^2+2h^2=2BCP$. Now

$$
\begin{aligned}
F(P,h)&=(P^2+2h^2)^2+h^2P^2\\
      &=P^2(4B^2C^2+h^2)\\
      &=\big(P(B^2+C^2)\big)^2.
\end{aligned}
$$

The last line uses $C^2=B^2+h$. This step needs no restriction on the
parities or common divisors of the original roots.

### 2. Reduce to an odd first coordinate

If $k>0$ and $k^2 N=t^2$, then $k\mid t$ by comparing prime exponents,
so $N=(t/k)^2$. In particular, dividing both coordinates by their gcd
preserves the property that $F$ is square, since $F(kx,ky)=k^4 F(x,y)$.
After this division the coordinates are coprime. If the first one is even,
write it as $2u$. The other coordinate $y$ is odd, and
$F(2u,y)=4F(y,u)$. Thus some positive pair with odd first coordinate has
square product.

Choose such a pair $(x,y)$ with $y$ as small as possible. Dividing by a
common divisor would preserve oddness of the first coordinate and would
decrease $y$ if the divisor exceeded one. Hence $x,y$ are coprime.

### 3. Split the product into two squares

A prime dividing both factors divides their difference $3y^2$.
If it divides $y$ then it also divides $x^2$, contradicting coprimality.
The only remaining possibility is 3. Squares modulo 3 are 0 and 1, so a
sum of two squares divisible by 3 forces both bases divisible by 3.
This is again impossible. Thus the two factors are coprime. Every prime
occurs to an even exponent in the product and occurs in at most one
factor. Each factor is therefore a square.

### 4. Use the same odd leg twice

The right triangles with legs $(x,y)$ and $(x,2y)$ are primitive since
$x$ is odd and coprime to $y$. Apply the primitive Pythagorean triple
theorem to each, with the positive hypotenuse and odd leg first. It gives

$$x=m^2-n^2=p^2-q^2,\qquad y=2mn,\qquad 2y=2pq.$$

Here $m,n,p,q$ are positive. Indeed the parametrization gives nonnegative
first parameters, and both products are positive. Exactly one of $p,q$
is odd. We have $pq=2mn$ and $m^2+q^2=p^2+n^2$.

Multiplying that sum identity by $p^2$ and using $(pq)^2=4m^2n^2$ gives

$$p^2(p^2+n^2)=m^2(p^2+4n^2).$$

Multiplying by the second factor on the right shows
$p^2 F(p,n)=[m(p^2+4n^2)]^2$. Cancelling the square as in step 2 proves
$F(p,n)$ is square. Exchanging $p,q$ and simultaneously $m,n$ gives the
same argument for $F(q,m)$.

If $p$ is odd, use $(p,n)$. Otherwise use $(q,m)$. Both $n$ and $m$ are
strictly smaller than $2mn=y$, contradicting minimality. Thus no such
progression exists.

### Checks on the argument

- Dropping the fourth condition would admit $1,25,49$. The product
  identity uses the fourth square through $AD$.
- There is no division by the first root. The case $a=0$ is included.
- The swap for an even first coordinate happens *before* minimization.
  It need not decrease the second coordinate.
- Both triples use the given positive odd leg with the same sign.
  Keeping both candidate pairs avoids a choice of parity for $p$.

The two related right triangles are inspired by
[Alf van der Poorten, *Fermat's Four Squares Theorem*, p. 2](https://arxiv.org/abs/0712.3850).
The product identity and choice between two smaller pairs let us avoid
factoring the parameters into four pairwise coprime pieces.
