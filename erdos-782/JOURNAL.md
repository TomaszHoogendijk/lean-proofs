> **AI disclosure:** the proof, the Lean code and this text were written by an AI (OpenAI Codex). "I"/"we" in the text refers to the AI. Tomasz Hoogendijk chose this problem from an AI-generated shortlist, directed the project and decided to publish the result. Claude (Anthropic) checked that the theorem matches the upstream statement and compiled it. This is a Lean proof of a known result, the four squares in arithmetic progression variant of Erdős #782. It is not a solution of an open problem.

# Learning journal · 782

## Story so far

### 1. Which four numbers are we ruling out?

I began with the exact statement in the pinned file. A four-term arithmetic
progression has the form a, a+d, a+2d, a+3d. The squares 1, 25, 49 have
equal gaps of 24. A fourth term would be 73, strictly between 8² and 9².
This is a good test for a proposed argument. If it already rules out the
first three, it has gone wrong. A search for the problem number also turned
up work on *quasi*-progressions, which allow gaps to vary. It does not settle
the particular claim here.

## Key concepts

### Equal gaps

Taking first differences is familiar from time series.
A constant difference means that the second difference vanishes.
For three adjacent squares x², y², z² this gives x² + z² = 2y².
For example 1 + 49 = 2 × 25.
A fourth square has to satisfy another equation using the same middle two.
A constant list cannot display four distinct elements of a set.

## The map

At the start only the statement has been located. The main obstacle is to
exploit the two overlapping equations without assuming any of their roots
is already positive or coprime to another.

## Lean notes

The target talks about a set. We will need to extract the start, gap and
four square roots from the actual definitions before using arithmetic.

## Milestone 2 · Designing the descent

### 2. A library search and two possible routes

Mathlib's sum of four squares theorem concerns expressions like
30 = 1² + 2² + 3² + 4². Those four squares have gaps 3, 5 and 7, so this
identity cannot settle our equal-gap question. I then compared the
[quartic descent at MathPages](https://www.mathpages.com/home/kmath044/kmath044.htm)
with [van der Poorten's right triangles](https://arxiv.org/abs/0712.3850).
The quartic approach is plausible because a rational quadratic with rational
roots has a square discriminant. For instance t²−5t+6 has discriminant 1.
But this route needs several sign and coprimality checks after extracting
that square. I chose the second approach because Lean already has the
parametrization for primitive right triangles.

### 3. Keeping the two factors together

The first calculation uses the middle product BC and the outer product
AD. With 1, 25, 49, 73 the corresponding *squared* products are 1225 and
73, differing by 1152 = 2 × 24². We would need the second product to
have an integer square root too. Under that hypothesis, P = BC+AD gives
a square value of F(P,h), where h is the gap. This removes a potential
mistake in assuming the four roots are already pairwise coprime. It also
handles a first root of zero without a special division.

I also considered splitting BC+AD and BC−AD into coprime factors
immediately. A common factor would break the inference that each factor
of a square is itself square. For example 6×24 is 144. Dividing by the
common factor 6 first gives 1×4 instead. Tracking powers of two in the
original roots would have complicated this approach. I tried thinking
of (BC+AD)/h as a fraction in lowest terms, then noticed the identity
survives clearing the denominator. This led to the polynomial
F(x,y)=(x²+y²)(x²+4y²) and a single gcd reduction.

### 4. Deciding what gets smaller

An initial thought was to split the equal products of parameters into
four coprime parts. For instance 6 × 35 = 10 × 21 can be rearranged as
(2 × 3)(5 × 7) = (2 × 5)(3 × 7). The catch is that all the new common
divisor and parity conditions then need proofs. Multiplying the equal-leg
identity by a square gives two candidates directly. In the first triangle
y = 2mn, so either second coordinate m or n is small enough. If m=3
and n=2, both are below 12. Taking whichever candidate has odd first
coordinate closes the descent on paper.

### Key concept · Infinite descent

A nonempty set of positive integers has a least element.
Suppose a counterexample exists and minimize one positive integer in it.
A rule making a smaller counterexample gives a contradiction.
For example if a positive integer were divisible by every power of two,
it would be even and halving it would give another such integer.
Here the measured integer is the second coordinate of a pair.
We must keep the first coordinate odd as well as decrease the second.

### Key concept · Coprimality and prime exponents

Coprime numbers have no common prime factor.
In a product, each prime's exponent is the sum of its two exponents.
A square has all these sums even.
If the factors are coprime, only one summand can be nonzero for each prime.
For example 9 × 16 = 144 gives two squares with different prime factors.
By contrast 2 × 8 = 16 shows why the coprimality check matters.

### Key concept · Primitive Pythagorean triples

A right triangle with whole-number sides satisfies x²+y²=z².
Call the triangle primitive if the two legs are coprime.
With the odd leg written first, the three sides can be written
m²−n², 2mn and m²+n² for coprime m,n of opposite parity.
For example m=3 and n=2 give 5,12,13.
Mathlib proves the converse we need, from a given triangle to m,n.
The second triangle shares the odd leg and doubles the other leg.

### Why the triangle formula works

For coprime positive legs x,y with x odd, the other leg y is even.
Two odd squares would sum to 2 modulo 4, impossible for a square.
The hypotenuse z is odd, so (z+x)/2 and (z−x)/2 are integers.
They are coprime since a common prime would divide z, x and hence y².
Their product (y/2)² is square, so the factors are squares m² and n².
Adding and subtracting gives z=m²+n², x=m²−n² and y=2mn.
For the 5,12,13 triangle the two factors are 9 and 4.

The same example shows why finding one triangle does not suffice.
Doubling the second leg gives 5² + 24² = 601. This lies strictly
between 24² and 25². The product F(5,12) = 169 × 601 cannot be a
square, since dividing out 13² would make 601 a square. The descent
starts only if **both** right triangles exist.

### Why the parity swap happens first

The identity F(2u,y)=4F(y,u) lets us make the first coordinate odd
once the pair is coprime. It can increase the quantity we want to
minimize. For example (10,3) becomes (3,5) and
109 × 136 = 4 × 34 × 109. This illustrates the identity, without
claiming either product is a square. Minimizing the second coordinate
only after arranging oddness avoids this trap.

**Map at this stage.** The proof in the README is complete on paper.
The delicate step for Lean is passing between natural-number divisibility
and the signed integers in the triangle theorem. No target is verified yet.

## Milestone 3 · Parameters checked

Lean accepted the common-factor cancellation, reduction to a coprime
pair, proof of coprimality of the two factors, splitting of a square
product, and conversion of a primitive triangle to positive parameters.

### Key concept · Working modulo 3

A remainder records where an integer sits in a cycle of length three.
The only input remainders are 0, 1, 2.
Squaring and reducing again sends them to 0, 1, 1.
For example 5² leaves remainder 1, and 7² also leaves remainder 1.
A sum of two such remainders can reach 0 modulo 3 only as 0 + 0.
This disposes of the exceptional prime left by the difference 3y².

### Lean notes

The square-cancellation lemma uses the implication k² divides t² ⇒ k
divides t. For example 9 divides 36, so 3 divides 6. This is the library
fact `Nat.pow_dvd_pow_iff`. The conversion to positive parameters took
more care. The triangle theorem works over signed integers and gives
a nonnegative m. Knowing that 2mn is positive makes n and m positive.
Only then can we move back to natural numbers without losing information.
Writing x+n²=m² also avoids natural subtraction, which would turn 2−5
into zero.

## Milestone 4 · Closing the loop

### 5. From a least counterexample to strong induction

Instead of explicitly choosing a least counterexample, I asked Lean to
prove for each y that all odd x fail. It may assume the claim for every
smaller second coordinate. For example, at y=12 it may use the claims for
both 2 and 3. Dividing by a gcd can leave the coordinate unchanged, so
that step alone would fail. The next pair strictly decreases it. Combining
the two bounds is exactly enough for the induction hypothesis.

### Key concept · Reading the Lean proof

`obtain` opens a package of evidence, such as a root B and B² = a+h.
`ring` verifies identities by expanding polynomials and collecting terms.
For example it proves (u+v)² = u²+2uv+v² without searching for an idea.
`omega` handles linear integer arithmetic, including constant remainders.
To prove n < 2mn I first supplied n ≤ mn from m ≥ 1.
Then the solver can treat mn as one number and finish by linear arithmetic.
`#print axioms` reports the assumptions left in the proof and its dependencies.

### Final map

The descent, the arithmetic impossibility including zero, and the set
formulation are all checked. The apparent possibility d=0 disappears
because the set would have cardinality one. No step of this variant is
open. The result only concerns exact progressions of length four.

## Milestone 5 · Replaying the proof

I rebuilt the project from the committed sources with cached dependencies.
The axiom report matched, and `lake env leanchecker -v Erdos782` replayed
the declarations in Lean's kernel. This extra check uses the imported
libraries as its starting point.

### Key concept · Reading the three names in the axiom report

An axiom report follows all dependencies of the theorem, including lemmas
used inside tactics. For example, an assumed four-squares theorem would
appear even if a helper lemma hid the direct call.
`propext` identifies logically equivalent propositions.
`Classical.choice` selects an element from evidence that a type is nonempty.
`Quot.sound` identifies representatives related by a quotient relation,
as when two fractions represent the same rational number.
These were the only three names in the report.

### Checking the original file context

As a final cross-check I sent Lean an in-memory copy of the complete
pinned problem file, inserting the helpers and the missing proof while
keeping the theorem header and attributes intact. Lean accepted it.
The other questions in that file still have their original placeholders.
The axiom report for this theorem was identical to the standalone one,
so it does not depend on those placeholders.
