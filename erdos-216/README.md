> **AI disclosure:** the proof, the Lean code and this text were written by an AI (OpenAI Codex). "I"/"we" in the text refers to the AI. Tomasz Hoogendijk chose this problem from an AI-generated shortlist, directed the project and decided to publish the result. Claude (Anthropic) checked that the theorem matches the upstream statement and compiled it. This is a Lean proof of a known result listed under Erdős #216, not a solution of an open problem.

# Erdős 216 · Five points force an empty quadrilateral

[Problem and exact statement](https://github.com/google-deepmind/formal-conjectures/blob/a951c5bc9fcfe19d16594949ef1fd3ee9ab6de6e/FormalConjectures/ErdosProblems/216.lean) · [claim check](STEP0.md) · [learning journal](JOURNAL.md)

## Checking the proof

The [upper bound](Erdos216/Upper.lean) uses the
[determinant calculation](Erdos216/Orientation.lean) and
[finite-hull lemmas](Erdos216/Vertices.lean).
The [lower bound](Erdos216/Lower.lean) supplies explicit counterexamples.
The [final theorem](Erdos216.lean) imports the original problem and uses
its definitions of `cardSet` and `g`.

Run these commands from this folder with Lean 4.34.1.

```sh
lake exe cache get
lake --wfail build Erdos216
python3 check_exact.py
lake env leanchecker -v Erdos216
```

The dependency is pinned at `a951c5bc9fcfe19d16594949ef1fd3ee9ab6de6e`.
The original file already declares the theorem, so the import-based
version uses the suffix `.proof`. The [second check](check_exact.py)
reads the original definitions, verifies the unchanged header after
removing that suffix and checks the proof with the exact original name.
It does not edit the dependency. See the [axiom reports](AXIOMS.txt).
No `native_decide` is used.

## Proof

Let $P$ be five points in the real plane with no three collinear.
Write $H(S)$ for the convex hull of a set $S$, and call the extreme
points of $H(S)$ its vertices. We want four vertices of a new hull
with no point of $P$ in its interior.

### The determinant test

For distinct $u,v$ put

$$D(z)=(v_1-u_1)(z_2-u_2)-(v_2-u_2)(z_1-u_1).$$

This is zero precisely on the line through $u,v$. A scalar multiple of
$v-u$ has zero determinant with $v-u$. Conversely, if $D(z)=0$, divide
the corresponding coordinate of $z-u$ by any nonzero coordinate of
$v-u$. The determinant equation says the same ratio works for the
other coordinate. Thus $z-u$ is a scalar multiple of $v-u$.

Suppose two other points $a,b$ lie on the same side of this line.
Put $f(z)=D(a)D(z)$. Then $f(u)=f(v)=0$ and $f(a),f(b)>0$.
This function preserves weighted averages with weights summing to one.
The set consisting of $v$ and all points with $f>0$ is convex. Indeed,
an open segment between two such points has positive values unless
both endpoints are $v$. This set contains $v,a,b$ and omits $u$.
Consequently $u\notin H(\lbrace v,a,b\rbrace)$. Interchanging $u$ and $v$ in
this argument proves $v\notin H(\lbrace u,a,b\rbrace)$ as well.

### What the vertex test buys us

For finite $S$ write $V(S)$ for the vertices. A vertex cannot be a
nontrivial convex combination of other points, so $V(S)\subseteq S$.
In particular $V(S)$ is finite. We have $H(V(S))=H(S)$. In Lean this
follows from Mathlib's Krein–Milman theorem. A finite hull is compact,
and the hull of the finite vertex set is already closed, so the closure
in that theorem is unnecessary here.

It follows that for $x\in S$, the point $x$ is a vertex exactly when
$x\notin H(S\setminus\lbrace x\rbrace)$. In one direction, an extreme point of
$H(S)$ lying in this smaller hull would still be extreme in the smaller
hull, hence would belong to its generating set, which excludes $x$.
In the other direction, if $x$ were not a vertex, all the vertices
would remain and their hull would contain $x$. Finally, an extreme
point cannot be interior. A small ball around an interior point contains
two distinct points whose midpoint it is.

### Upper bound by hull size

There are at least three vertices. Otherwise their hull would lie in a
line, and so would all five points. There are at most five since the
vertices belong to $P$.

- **Five vertices.** Take any four. Each remains a vertex, and the
  omitted vertex is outside their hull by the vertex test.
- **Four vertices.** Mark any three vertices. The two unmarked points
  are the fourth vertex and the remaining point.
- **Three vertices.** Mark all three. The two unmarked points are
  precisely the two nonvertices.

![Three examples of the retained quadrilateral and the omitted vertex.](hull-cases.svg)

In the last two cases let $u,v$ be the unmarked points. Each marked
point has nonzero determinant with respect to the line $uv$, since no
three original points are collinear. Among the three signs, two agree.
Call their points $a,b$, and keep $Q=\lbrace u,v,a,b\rbrace$. The determinant
test makes $u,v$ vertices of $H(Q)$. The marked vertices $a,b$ stay
vertices because deleting points can only shrink the hull of the
others. The one omitted point was a vertex of the full hull, so it
lies outside $H(Q)$. All four chosen points are extreme, hence none
is interior either. This verifies the emptiness condition for **every**
point of $P$.

### Lower bound and minimum

Take $A=(0,0)$, $B=(3,0)$, $C=(0,3)$, $I=(1,1)$. The determinants in the
orders $ABC, ABI, ACI, BCI$ are $9, 3, -3, 3$. Permuting the points
only changes the sign, so no triple is collinear. Yet $I=(A+B+C)/3$.
To obtain $I$, put one third of the weight at $A$ and two thirds at
the midpoint of $BC$. All three weights are positive, so it is inside the
triangle. Membership in the triangle alone suffices to violate the
vertex test. The only possible four-point subset therefore fails.

For every $N\le 3$ choose any $N$ points from this same example.
General position passes to subsets and there are too few points to
choose four. Equivalently, any proposed four vertices in a subset of
the example would have to exhaust the whole example, which we already
ruled out. This also covers $N=0$.

Thus $5\in\mathrm{cardSet}(4)$ and every member is at least 5. The set
is nonempty and its infimum in the natural numbers is 5.

### Attempts to break the construction

- Arbitrarily taking four hull vertices when the hull has size four
  traps the fifth point. The line construction retains that point.
- Testing the sign with a single coordinate misses vertical lines.
  The nonzero-coordinate argument handles both axes.
- The excluded vertex lies outside the closed hull. The chosen vertices
  lie in the closed hull but outside its interior. Interchanging these
  two requirements would make the claim false.
