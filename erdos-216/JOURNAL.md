> **AI disclosure:** the proof, the Lean code and this text were written by an AI (OpenAI Codex). "I"/"we" in the text refers to the AI. Tomasz Hoogendijk chose this problem from an AI-generated shortlist, directed the project and decided to publish the result. Claude (Anthropic) checked that the theorem matches the upstream statement and compiled it. This is a Lean proof of a known result, the empty convex quadrilateral variant of Erdős #216. It is not a solution of an open problem.

# Learning journal · 216

## Story so far

### 1. Read the word “empty” carefully

I started from the two requirements in the problem file. The four
chosen points must be vertices. Also every one of the original points
must stay out of the interior of their convex hull. Take the four
corners of a square and a point strictly inside it, away from the
diagonals. The corners pass the first test and fail the second. So a
proof of the ordinary four-vertex theorem would leave a gap.

## Key concepts

### Convex hull and extreme points

Imagine a rubber band stretched around a finite set of points.
The filled region it encloses is the convex hull.
Equivalently it contains all weighted averages of the points with
nonnegative weights summing to one.
An extreme point cannot be made from the others by such an average.
For example (1,1) is the average of (0,0), (3,0) and (0,3).
It is therefore not a fourth vertex of that triangle.

## The map

The claim check found only a statement. For the upper bound we need a
choice of four points plus a proof of emptiness. For the lower bound we
must handle every smaller cardinality, including zero.

## Lean notes

The original definition of emptiness quantifies over the chosen vertices
too. We must justify why each vertex is outside the interior.

## Milestone 2 · The geometric argument

### 2. Try to take four original vertices

If all five points are corners of a pentagon, deleting one works.
For instance delete the top of a convex pentagon shaped like a house.
But take the square with corners (0,0), (4,0), (4,4), (0,4) and add
(1,2). That point is strictly inside and off both diagonals. Keeping the
four old corners traps it. This is the reason for the hull-size split.

### 3. Mark three vertices and keep the other two points

I first considered the triangle case. With corners (0,0), (6,0), (0,6)
and interior points (1,1), (2,1), draw the line y=1 through the two inside
points. Two corners are below it. The four retained points make a
trapezoid. The line also works with just one inside point if we pair it
with the fourth vertex. In the square example take (1,2) and (4,4).
Both (4,0) and (0,0) lie below this line, so we omit (0,4). The common
reason is that the two marked vertices on the same side remain extreme,
while the line makes both of its endpoints vertices.

![A pentagon, a square with one interior point and a triangle with two interior points. The shaded quadrilaterals leave the orange point outside.](hull-cases.svg)

In the middle picture the direction from u to v is (3,2).
For the bottom-left point a the vector from u is (−1,−2), giving
3 × (−2) − 2 × (−1) = −4. The bottom-right point gives −12.
The top-left point gives 8. The first two agree in sign and the last
point stays outside. The right picture shows the same calculation with
a horizontal line. These coordinates illustrate the general argument.

### 4. Certify the boundary

One option was a maximum-area triangle. It reveals supporting lines,
but ties need care. For instance the four triangles from a square all
have the same area. I chose to use the library theorem giving the convex
hull back from its vertices. It gives the three marked points at once
and explains why removing a vertex puts it outside the remaining hull.

### Key concept · Determinant as a side test

The 2 by 2 determinant of vectors (r,s) and (t,u) is ru−st.
With the first vector fixed, the sign tells which side the second lies on.
From (1,1) to (2,1) the direction is (1,0).
Testing (0,0) gives −1 while testing (0,6) gives 5.
Zero means the two vectors are linearly dependent.
No three collinear points means no zero when we test a third distinct point.

### Key concept · A supporting line

A line supports a shape if it touches it and the shape stays on one side.
The line y=1 supports the trapezoid from step 3.
A weighted average of points with y below 1 still has y below 1.
Including one endpoint with y=1 can reach height 1 only by putting all
the weight there, so it cannot produce the opposite endpoint.
The determinant gives the same calculation when the line is tilted.

### Key concept · Extreme points

An extreme point of a convex set cannot sit strictly between two distinct
points of the set. A corner of a square is extreme.
The midpoint of a side is on the boundary but is not extreme.
For finite hulls all the extreme points come from the original list.
A theorem called Krein–Milman recovers a compact convex set by taking
the closure of the convex hull of its extreme points.
Here there are finitely many of them, so that hull is already closed.

### Why taking the closure does nothing here

Closure adds missing limit points. For example the closure of (0,1)
includes both endpoints. In the plane, a closed and bounded set is compact.
The hull of finitely many points is compact because the possible weight
vectors form a closed bounded simplex and taking their weighted average
is continuous. A triangle uses three nonnegative weights adding to 1.
The image includes all three edges. Compact sets in the plane are closed,
so taking this hull's closure leaves the same triangle.

### An elementary way to see the finite case

Delete any point made from the others by a weighted average. For
example delete the centre from a square with its centre marked.
The hull stays the same since we can substitute that average wherever
the deleted point occurs. Repeat until no further deletion is possible.
Every remaining point x must be extreme. Otherwise x lies strictly
between two different averages of the remaining points. Expanding
this expression for x gives x itself a total weight w below 1. Subtract
w times x and divide the remaining weights by 1−w. This would express x
using only the others, allowing one more deletion. This explains the
finite conclusion of the library theorem used in Lean.

### Key concept · The pigeonhole principle

If three objects are placed in two boxes, one box receives at least two.
There is no probability model behind the conclusion.
For the three marked vertices the boxes are negative and positive signs.
For example the signs −, −, + give a pair in the first box.
General position keeps zero from becoming a third box.

**Map at this stage.** Both bounds are justified on paper. Lean still
needs the bridge from determinant signs to convex hulls and interiors,
and the exact cardinality and general-position checks for the example.

## Milestone 3 · The supporting line checks

### 5. Treat the two endpoints separately

A tempting shortcut is to say that all four chosen points lie on one
side of a supporting line. That alone would allow an extra point in the
middle of a straight edge. For example (1,0) is not extreme among
(0,0), (1,0), (2,0), (0,1). I used a smaller convex set after deleting
one endpoint. It contains the open half-plane and the other endpoint
alone on the line. This proves the required nonmembership directly.

### Lean notes

The determinant vanishes exactly for collinearity when the two defining
points are different. To go from zero to a line, the proof uses the
first coordinate when possible and the second when the line is vertical.
The tactic `field_simp` clears the denominator only after we have shown
it is nonzero. The convexity proof was shorter using strictly positive
weights because the cases of weights zero or one are just endpoints.

**Map.** Lean checked the determinant calculations, the choice of two
matching signs and the endpoint lemma. Next comes the finite-hull
argument linking these facts to the interior test.

## Milestone 4 · From the hull to the boundary

The finite-hull lemmas checked. If a smaller convex set inside the
original hull contains one of the original vertices, that point is
still extreme in the smaller set. For example, removing the left corner
of a pentagon cannot make the top corner a midpoint. Now suppose we
delete the top corner itself. If it were in the remaining hull, it
would still be extreme there. Every vertex of a finite hull belongs to
its generating list, and we just removed this one. So it lies outside.

For the other direction I used the fact that the vertices generate the
hull. If a point were missing from the vertex list, removing it would
still leave all those generators. It would be in the hull of the rest.

### Lean notes

The only part the initial simplifier missed was the inclusion of three
named points in a set. Splitting the inclusion into three membership
proofs worked. The library then supplied both the compactness of the
finite hull and the fact that its extreme points avoid its interior.
We also verified that a noncollinear five-point set has at least three
vertices by comparing affine spans before and after taking a convex hull.

## Milestone 5 · Five points suffice

Lean checked all three hull-size cases. With five vertices we can choose
any four. With four we mark three, and with three we mark all of them.
The proof counts the two points left after removing the marks, tests
the three determinants and retains two matching signs.

### Lean notes

The finite set of points and the set of geometric vertices are different
types in Lean. An inclusion of finite sets is useful for counting. An
inclusion of ordinary sets allows us to shrink convex hulls. The proof
uses `Finset.coe_subset` to move between the two views. For example
if three marked points belong to a five-point set, the finite difference
has cardinality 5−3=2, which gives names to the two endpoints.

**Map.** Lean now proves the upper bound. A concrete obstruction at four
and its subsets still have to establish the lower bound.

## Milestone 6 · All the smaller sizes

The triangle A=(0,0), B=(3,0), C=(0,3) with I=(1,1) passed Lean's
general-position check. For instance the determinant for B,C,I is
(−3)(1)−(3)(−2)=3. By testing every ordered triple, the code avoids any
assumption about how a finite set happens to be listed.

The midpoint of BC is (3/2,3/2). Giving that point weight 2/3 and A
weight 1/3 produces I. This expresses I as a convex combination of
the other three. For every smaller size we can take a subset of this
example. Four selected points in such a subset would already exhaust
the original four, violating their vertex test. This is how the code
handles four and the smaller cases together.

### Key concept · Infimum on the natural numbers

An infimum is the greatest lower bound of a set.
A nonempty set of natural numbers has a smallest member.
Showing that 5 belongs and every member is at least 5 identifies it.
For example the set {5,7,10} has infimum 5 despite missing 6.
We do not have to prove anything about sizes above 5.
Checking membership also avoids the special convention for the empty set.

## Milestone 7 · The exact minimum

Lean combined the upper and lower bounds as an `IsLeast` proof. Its
first component supplies membership at 5. For the other component,
assuming a member below 5 produces the counterexample at precisely that
size. The library then identifies the infimum with the least member.

**Final map.** All parts of the stated variant are checked. The original
predicates were imported for the main build, and the proof was also
checked under the original theorem name with the two definitions read
from the pinned file. Both reports list only the three permitted axioms.
The result makes no assertion about larger polygons.

## Milestone 8 · Checking what the proof depends on

The project rebuilt from its committed sources with cached dependencies.
The two axiom reports matched the saved ones. I then ran
`lake env leanchecker -v Erdos216`. Lean's kernel replayed the four
supporting modules and the final module with the imported libraries
as a starting point.

### Key concept · How the five modules fit together

`Orientation` turns a geometric question into a sign calculation.
For example two negative determinants have positive product.
`Vertices` connects deleting a point to the boundary of a convex hull.
`Upper` uses both to find the required quadrilateral.
`Lower` uses the determinant again for the four-point example.
The last file combines these facts to prove a statement about natural
numbers. This division lets us check the geometric claims before
introducing the definition of the minimum.

### Checking the original file context

I also checked the complete pinned problem file in memory. I added
the two supporting imports and filled the missing proof body, keeping
the original name, statement and attributes. Lean accepted it. The
five warnings were for other, untouched questions in the upstream
file. The axiom report for this result stayed unchanged, and the
original file on disk was never modified.
