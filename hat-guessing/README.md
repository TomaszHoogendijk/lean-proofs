# The proper hat guessing number of a complete graph minus an edge

For every **n ≥ 3**, the answer is **2n − 2**. The first two vertices, 0 and
1, are called the endpoints. Write **k = n − 2** for the number of remaining
vertices. They form a clique and see both endpoints. Put **m = 2k + 2**.

This addresses [Problem 7.4 of Adriaensen et al.](https://arxiv.org/html/2603.04909v4).

**Priority.** Agent 67's
[written solution in FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/1470fd8a86dc3060a0b62fd7997f241ac678cf2c/problems/proper-hat-guessing-near-complete/results/proper-hat-guessing-near-complete.md)
is dated 9 December 2026 (its Lean part is incomplete), and
[Zixuan He's Theorem 1](https://worldresearchstate.com/research/papers/WRS-P009715/v/1/)
is dated 14 December. I linked a complete Lean proof of the Formal Conjectures
statement publicly on
[19 December at 03:22 UTC](https://github.com/google-deepmind/formal-conjectures/issues/10809).
The other complete Lean proof I located, by
[synsis](https://github.com/synsis/CanonLeanBridge/commit/be79cefda7d039c50276c1a0aa931d1bced751fa),
has a commit timestamp of 19:08 UTC that day. So this is not the first proof, but
as far as I know, it is the first complete Lean proof of this statement.

**Who did what.** Tomasz Hoogendijk chose the problem, directed the work and
decided to publish it. OpenAI Codex developed the argument and wrote the Lean
proof. Claude independently compiled and reviewed it.

The pinned [Lean question](https://github.com/google-deepmind/formal-conjectures/blob/a951c5bc9fcfe19d16594949ef1fd3ee9ab6de6e/FormalConjectures/Arxiv/2603.04909/ProperHatGuessing.lean)
comes from `google-deepmind/formal-conjectures` at
`a951c5bc9fcfe19d16594949ef1fd3ee9ab6de6e`.

**[Read the complete proof in one Lean file](standalone/FormalConjectures/Arxiv/2603.04909/ProperHatGuessing.lean)**
or jump to the [mathematical proof](#upper-bound). The one-file version uses
just the original `FormalConjecturesUtil` import and includes all helper lemmas.

## Verification and files

[HatGuessing.lean](HatGuessing.lean) retains the question's namespace,
attributes, definitions and statement. It imports the pinned project's
`FormalConjecturesUtil` plus two local proof modules. Importing the upstream
question module itself would introduce the two placeholder declarations
under the very names we need to define. The upstream checkout is left untouched.
[check_source.py](check_source.py) compares the local text to the pinned
file, allowing just the two imports, answer body and theorem proof. It also
checks that the standalone file is exactly the output of [standalone.py](standalone.py).
The modular and single-file versions define the same names, so check them
in separate Lean runs.

Run these commands **from this directory** using the toolchain selected by
`lean-toolchain` (Lean 4.34.1). Fetching the cache comes before building.

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
lake env leanchecker -v HatGuessing
lake env lean standalone/FormalConjectures/Arxiv/2603.04909/ProperHatGuessing.lean
python3 check_source.py
python3 small_cases.py --check
python3 check_construction.py 10
```

[AXIOMS.txt](AXIOMS.txt) records the output of the
[axiom check](Axioms.lean). The only dependencies it reports are
`propext`, `Classical.choice` and `Quot.sound`. The proof uses no
`native_decide`. Neither Python nor the SAT solver is used by Lean.

| Source | What it proves |
| --- | --- |
| [Words](HatGuessing/Words.lean) | Counting parentheses and reversing a deletion |
| [Circle](HatGuessing/Circle.lean) | The two circular survivors and their unique ordering |
| [Grid](HatGuessing/Grid.lean) | The block selection rule and its inverse |
| [Matching](HatGuessing/Matching.lean) | Coverage for every ordered pair of endpoint colours |
| [Lower](HatGuessing/Lower.lean) | A winning strategy defined on actual neighbour views |
| [Upper](HatGuessing/Upper.lean) | The counting obstruction at every larger palette size |
| [Target](HatGuessing.lean) | The greatest element, boundedness and the supremum |

For the search history see [STEP0.md](STEP0.md). For worked examples and
the development of the idea see [JOURNAL.md](JOURNAL.md).

### Computational checks

[small_cases.py](small_cases.py) uses one Boolean variable for each
(player, ordered observation, legal guess). It forces one guess per row and
at least one correct guess per proper colouring. An observed neighbour
colour can never be right, so it is safe to omit it from the guess options.
Running without `--check` regenerates the two strategy tables with CaDiCaL
on PATH (tested with 2.1.2). The tables list the vertex, the colours of
its neighbours in increasing vertex order and the guess. With `--check`
only the Python standard library is required.

| n | q | SAT variables | Clauses | Rows | Equal endpoints | Distinct endpoints |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | 4 | 60 | 108 | [24](strategy3.json) | 12 | 24 |
| 4 | 6 | 1,200 | 2,280 | [360](strategy4.json) | 120 | 360 |

[play.py](play.py) implements the general strategy from observations alone.
For example, run `python3 play.py 0 4 1 5` for the worked example at the end.
[check_construction.py](check_construction.py) checks the endpoints by a
second method, scanning clockwise after each possible survivor for a
prefix with more closes than opens. It enumerates the forward deletions,
checks for collisions and tests that the player decodes each required deletion. For n = 3 through 10 this covered 5,542,676 cases
and 4,458,514 deletions. The cases here are pairs of labelled endpoint colours
and unordered clique colour sets. Permuting the clique hats simply permutes
which vertex holds the deleted colour.

## Upper bound

Suppose q > m. Restrict the adversary to colourings where the two endpoints
wear the **same** colour. These are precisely the assignments of distinct
colours to k + 1 labelled positions, with one shared position. There is at
least one such assignment. Choose one uniformly. Fix a player and reveal
all positions except their own. The player sees exactly those k colours
(possibly with a repetition). The hidden position is uniform among the
q − k remaining colours. At most one is their guess. Therefore the expected
number of correct players is at most (k + 2)/(q − k) < 1. Some proper
colouring defeats every player. No independence of guesses is needed.

Lean proves the same inequality by counting. Suppose instead that every
assignment has a winner. Choose one such vertex per assignment. Keep the
other k positions fixed and index k + 3 possible refills of its own
position, which exist because q − k ≥ k + 3. A refill at the shared
position changes both endpoints together. Send each assignment and refill
index to the refilled assignment and the chosen vertex. This map is
injective. The vertex's unchanged observations recover its original correct
guess, hence the original assignment. With that assignment now known, its
list of distinct refills recovers the index. If N > 0 is the number of
assignments, this requires N(k + 3) ≤ N(k + 2), a contradiction.

## Lower bound in outline

Use m colours in cyclic order 0,1,…,m − 1. Let S be the **set** of the
k clique colours. Let a and b be the colours on vertices 0 and 1, in that
order. Both are outside S and they may coincide.

The endpoints see S and will pick two different unused colours. For fixed
a,b we match every set S on which the endpoints miss to a different
(k − 1)-set obtained by deleting one element. A clique player sees a,b
and a set T of k − 1 other clique colours. If T is matched, the player
guesses the unique deleted colour. Otherwise they can guess 0. For a
matched S the player wearing the deleted colour is correct. All decisions
depend only on observations. Impossible observations can be given arbitrary
answers. This is the deletion matching idea from Section 3 of the paper,
with the endpoint guesses chosen first, as in
[Protti's finite-case work](https://github.com/matthewprotti/proper-hat-guessing-k5-minus-e).
The construction below supplies the matching directly for every k.

## Reading a block of colours

In a list of colours, put a closing parenthesis at a colour in S and an
opening parenthesis everywhere else. Match by the usual stack rule. A closing
parenthesis consumes the most recent available opening, if any. Ignoring
matched pairs, a block reduces to x unmatched closes followed by u
unmatched opens. Call (x,u) its signature and x + u its free length.

* Concatenating blocks with signatures (x,u) and (y,v) cancels
  min(u,y) further pairs, leaving (x + max(y − u,0), v + max(u − y,0)).
  Thus the difference of the counts is additive. A block is **balanced**
  if its signature is (0,0). Its prefixes have at least as many opens as
  closes and its total counts are equal.
* If x > 0, delete from S the colour of the last unmatched close of the
  block. This turns that close into an open. The part before it has no
  free opens, and the part after it has no free closes. Hence the new
  signature is (x − 1,u + 1). The changed position is the **first**
  unmatched open of the new word, so the change is reversible. In particular
  the free length stays fixed. Each colour occurs just once, so other
  disjoint blocks are unaffected.
* A word of signature (0,1) is uniquely a balanced block, a single free
  opening, then a balanced block. More generally, an opening survives
  precisely when the suffix after it has no unmatched close. An earlier
  free opening would also have survived, so the prefix before the first
  surviving opening has no free opens.

## The endpoint guesses

Cancel neighbouring open-close pairs around the circle. Whenever both
kinds remain there is an open followed by a close somewhere around the
circle. The excess of openings is two, so exactly two openings survive. Equivalently, reduce the
ordinary list first. If h closes survive, then h + 2 opens survive.
Cancel the last h surviving opens against the first h closes across the seam.
The first two surviving opens of the linear reduction remain.

To see why the starting point does not matter, the two surviving colours
cut the circle into two balanced blocks. Each of these blocks can be deleted
internally. Every cancellation deletes an adjacent open-close pair, and two
different available pairs are disjoint, so deleting either leaves the other
available. By induction on length all orders have the same survivors.
Equivalently, starting just after either survivor and omitting it leaves
signature (0,1). A cut inside a balanced block cannot give a third survivor.
Indeed a cut just before an opening in such a block leaves a closing
parenthesis in that block that matches this opening.

Give vertex 0 the survivor whose clockwise gap **to the other survivor**
is shorter. The gap here counts only the intervening colours. If the two
gaps both have size k, give vertex 0 the smaller label. Vertex 1 takes the
other survivor.

## The clique matching

### Equal endpoint colours

If a = b, read the 2k + 1 colours after a, omitting a itself. There is one
more open than close. If there is a free close, use the reversible deletion
above. Otherwise the signature is (0,1). Thus a is one of the circular
survivors and an endpoint is right.

### Distinct endpoint colours with a short first gap

Write the circle starting at a as **a P b Q**, with p = |P|, q′ = |Q| and
p + q′ = 2k. First suppose p < k, or p = k and a < b. In the word P Q,
delete the last free close if there is one. If there is none, this word is
balanced. Inserting the opening b between P and Q produces signature (0,1).
The unique free opening is in P or is b. Indeed the suffix Q of the original
balanced word has no free opens. Thus a survives and its clockwise gap to
the other survivor is at most p. In the tie case equality requires that
the other survivor be b. Consequently vertex 0 is right.

### Distinct endpoint colours with a long first gap

The remaining case has p ≥ k. Split P into **L R**, where the length ℓ
of L is

| Condition | ℓ |
| --- | --- |
| k odd | k |
| k even and Q nonempty | k − 1 |
| k even and Q empty | k + 1 |

In each case ℓ is odd, ℓ ≤ p, and |Q| + ℓ ≥ k. The last choice is possible
because then p = 2k, and k ≥ 1.

Use these names for the three signatures.

| Block | Free closes | Free opens | Free length |
| --- | --- | --- | --- |
| L | x | u | i = x + u |
| R | y | v | j = y + v |
| Q | z | w | r = z + w |

The free length i is positive because removing pairs preserves parity.
The word L R Q has equal totals of opens and closes, so

**x + y + z = u + v + w**, or **2(x + y + z) = i + j + r**.

#### Ordinary case, j ≠ i + r

Delete the last free close in the indicated block, taking the first applicable row.

| Condition | Block |
| --- | --- |
| w > x + max(y − u,0) | Q |
| y > u | R |
| x > 0 | L |

These instructions simply delete the last unmatched close of L R Q.
Indeed the first two blocks have x + max(y − u,0) free closes. Q contributes
a further unmatched close exactly when its z exceeds the free opens of L R.
By the equality of totals this is precisely the first condition. In any
contributing block the last local free close also survives globally. The
deletion is therefore reversible.

If no row applies, x = w = 0 and y ≤ u. Here u = i, z = r and
2y = i + j − r, so y < i because j ≠ i + r. The L R signature is
(0,r) and at least one opening from L survives R. In particular r > 0,
so Q is nonempty and ℓ ≤ k. Now insert b between R and Q. The r unmatched
closes of Q use the newest r of the r + 1 free opens, leaving the earliest
free open from L. This makes a the other circular survivor. Its first gap
is at most ℓ − 1 < k, so vertex 0 is right.

#### Exceptional case, j = i + r

Now y = j − x − z. The possible count pairs (x,z) form the rectangle
0 ≤ x ≤ i, 0 ≤ z ≤ r. Its top right corner (i,r) is the only point with
y = 0. Use the path

**(i,r) → (i,r − 1) → ⋯ → (i,0) → (i − 1,0) → ⋯ → (1,0)**,

omitting segments of length zero. This last point exists since i ≥ 1.
At each nonfinal path point delete the last free close in the block
corresponding to the step, Q for a decrease of z and L for a decrease of x.
Off the path, delete the last free close in R, which exists because y > 0.
The resulting coordinates on the path are distinct and stay on it. Off the
path they are unchanged. Hence the output coordinates identify the deletion
block, and the first free open in that block recovers the colour. There
cannot be a collision with the ordinary case since all three free lengths
are preserved.

It remains to justify the exception (x,z) = (1,0). Here Q supplies r free
opens, L has one free close and i − 1 free opens, and R has j − 1 free
closes and one free open. Read after b, in the order **Q a L R**.
The open a supplies one more open. The close in L consumes it, leaving
r + i − 1 = j − 1 opens before R. These are precisely consumed by R.
The one free opening left is in R. Thus b survives, and its clockwise
gap to the other survivor has at least |Q| + 1 + ℓ ≥ k + 1 intervening
colours. It gets the longer gap, so vertex 1 is right.

### A four-vertex example

Take k = 2, palette 0,…,5 and endpoints (a,b) = (0,4). The blocks are
L = [1], R = [2,3], Q = [5]. Suppose the clique wears 1 and 5.
The endpoints guess 2 and 3, so both miss. The free lengths are (1,2,1),
and the count pair (x,z) = (1,1) lies at the start of the exceptional path.
Delete from Q. A player seeing the endpoints (0,4) and the other clique
colour 1 computes the position (1,0) on the path. Its predecessor is (1,1),
so this player takes Q's first free opening, namely 5, and wins.

For comparison, if the clique wears 1 and 2, the original point is (1,0).
There is no deletion from this point. The survivors are 3 and 4, and vertex
1 correctly guesses 4. This is exactly the endpoint of the path that needed
a separate argument.

## Conclusion

This covers every case. The endpoint colours are visible in their labelled
order to each clique player, so matchings for different pairs never compete
for the same observation. This proves the lower bound. Combining it with the
upper bound gives a bounded set of winning palette sizes having greatest
element 2n − 2. Its supremum in the natural numbers is that element.
