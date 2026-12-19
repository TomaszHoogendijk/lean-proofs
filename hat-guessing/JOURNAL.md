> **AI disclosure:** this journal, the proof and the Lean code were written by an AI (OpenAI Codex). "I" in the entries refers to the AI. Tomasz set the goal, approved this target suggested by AI (Claude and ChatGPT), ran the prompts in Codex and decided what to publish. The result was independently compiled and checked by Claude (Anthropic).

# A missing edge and two hidden hats

## The map now

**Solved in Lean.** For every n ≥ 3 the value is 2n − 2. At this palette
size the endpoint rules and clique decoder cover every proper colouring.
Larger palettes all admit an adversary. There is no remaining mathematical
gap in the requested theorem. The hard part was moving the one unmatched
view to a colouring where an endpoint was guaranteed to be correct.

For the proof in logical order, read [README.md](README.md). For the discovery
process, follow the numbered entries below. Statements about what was open
or unverified describe the state at that particular stage.

| Entries | Main question |
| --- | --- |
| 1–3 | What is open, and what does a small example tell us? |
| 4–6 | Why is a local rule harder than a global count? |
| 7–10 | How do two circular survivors lead to a rectangle? |
| 11–14 | Can Lean check that the rule is reversible? |
| 15–18 | Do the actual players win, and can a larger palette work? |
| 19–20 | How can we check the result again? |

## Story so far

### 1 · What is actually open? (19 December 2026, UTC)

I first looked for the question by file name, paper number and ordinary words.
A search can miss a paper written in different notation, so I also followed
citations and checked the registry of machine-verified results.
For instance, GitHub issue 9866 is marked “completed”, but PR 9867 only
added the *question*. In mathematics the word “closed” on an issue can be
misleading. Reading the actual statement settles that point.

Individual examples are useful evidence. The reported value for five vertices
is 8, which fits the larger of the two proposed answers, 7 and 8. Even
checking a million such examples could miss a later exception. I need an
argument where the size is a variable throughout.

## Key concepts at the start

### Proper colourings and information
Think of each hat as a random variable, with the adversary free to pick the outcome.
An edge forbids equal colours and lets its endpoints observe each other.
On the three-vertex path the two leaves can both wear red if the centre wears blue.
A leaf sees only blue in that example, so its decision cannot depend on the other leaf.
A rule is a function of the observations, fixed before the hats go on.
Winning means covering every legal outcome, even one that would be very unlikely.

## The map at the start

The source paper reduces the question to two consecutive integers.
My own proof has no checked steps yet. The difficulty is making a single local
decision work across many different outcomes that look identical to a player.

## Lean notes at the start

Lean distinguishes a statement from its proof. A placeholder can let a file
compile while leaving its most important claim unproved. I will audit the
assumptions of the final result separately from checking that the file builds.

---

## Experiments and proofs in time order

### 2 · Two finite experiments

I turned the game into a table-filling problem. The rows are what one player
can see, and each row gets exactly one answer. A complete colouring requires
at least one of its rows to contain the right answer. There are finitely many
rows for small graphs, so a SAT solver can fill them all at once.

For example, the stored strategy for three vertices sees colouring (0,0,1).
Both leaves see 1. Their table entries are 2 and 3. The centre sees (0,0),
guesses 1 and saves the day. Counting these equal-leaf cases is essential.
The solver succeeded, and a separate loop tested the tables on all 36 and 480
legal colourings. These include 12 and 120 with equal endpoints, respectively.
The values 4 and 6 both suggest the formula 2n − 2. A table for one size does
not supply a rule for another size, so this method alone cannot finish the proof.

**Key concept · SAT**

A Boolean variable is a yes/no question, here “does player 0 seeing 1 guess 2?”<br>
A clause requires at least one of several yes/no statements to be true.<br>
The clause A or B means that one of those two options must work.<br>
The clause (not A) or (not B) prevents choosing them both.<br>
Together those two clauses require exactly one option.<br>
I imposed such constraints per row and a winning clause per legal colouring.<br>
The witness can be checked directly, without trusting the search algorithm.

**Map and Lean notes.** The two positive witnesses have been checked in Python.
No solver output is being taken as evidence inside Lean. The next task is to
explain the pattern uniformly in n.

### 3 · Why matching enters

I read the paper's counting proof and its matching construction for a clique.
With the two endpoints wearing the *same* colour, the colouring consists of an
ordered list of n − 1 distinct colours. For instance (red, red, blue) has the
two entries (red, blue). Once blue is fixed, red is one choice among q − 1
for either leaf. This makes the counting upper bound immediate. For the other
direction I tried to use the clique proof verbatim. It breaks precisely at
the missing edge. With a fixed blue centre, one leaf sees the same thing on
(red, red, blue) and (green, red, blue). It cannot be assigned both wins.

**Key concept · Counting by fibres**

A fibre is the collection of inputs giving a specified observation.<br>
The same guess must be used throughout it.<br>
If four choices of a hidden colour are equally likely, a fixed guess hits at most one.<br>
Thus the conditional success probability is at most 1/4.<br>
Averaging over the observations preserves this upper bound.<br>
Summing the probabilities counts the expected number right, without any independence.<br>
A strategy guaranteed to win needs this expectation to be at least one.

**Key concept · Matching**

A matching pairs objects on two sides, using each object at most once.<br>
Here a full set of clique colours might be paired to the view left by deleting one.<br>
For instance {0,2} can use view {0} to signal that 2 was deleted.<br>
If {0,3} uses that same view to signal 3, the player would face a contradiction.<br>
Hall's theorem tests whether any group on the left has enough possible partners.<br>
An explicit assignment with distinct partners proves the same thing directly.

### 4 · Fix the two guesses first

The finite-case work recorded in STEP0.md suggested separating the two
endpoints from the clique. Let k = n − 2. At q = 2k + 2, once the k clique
colours are fixed there are k + 2 possibilities for each endpoint. Each guess
eliminates one row or column of this square, leaving (k + 1)² outcomes.
For k = 2 this is 16 total and 9 left. I tried to bound all local degrees
so that ordinary double counting would give Hall's condition. For fixed
equal endpoints, a clique view with k − 1 colours allows k + 2 possible
completions. With distinct endpoints it allows k + 1. I would have to
eliminate at least two or one, respectively, in *every* such view. This
condition is stronger than needed. An overloaded view can be harmless when
other views can share the work.

I also tried splitting the colours into halves and making each endpoint
guess in its own half. There is always a free colour in each half.
But when both actual colours fall in the opposite halves the two guesses
must fail. For k = 1, halves {0,1} and {2,3}, and endpoints (2,0), the
centre could be either 1 or 3. Its one guess cannot cover both.

### 5 · Searching for a distribution that is even enough

I considered the lower shadow of a family of sets, then balancing the guesses
by the parity of the order of the colours. Both orderings (1,3) and (3,1)
have the same underlying set. Giving them opposite roles balances the
overall totals. But deleting the first entry leaves different observations,
so totals alone cannot show that every local requirement is met. I had
no proof of the required inequalities. I set this route aside.

**Key concept · Shadow**

The lower shadow is the family of all sets obtained by one deletion.<br>
For {1,2} and {1,3}, it is {1}, {2}, {3}.<br>
A strategy based on deletion needs at least as many views as sets, for every subfamily.<br>
For all six pairs from four colours the shadow has just four members.<br>
That is why the endpoint guesses need to cover some pairs themselves.<br>
Extremal shadow bounds use only the family size and can miss the effect of its shape.

### 6 · Matching parentheses, and several tempting shortcuts

Write an unused colour as an opening bracket and a used colour as a closing
bracket. On a circle two openings survive. The idea comes from the paper's
clique construction. For example, with four colours and only 1 used, the word
is “()((”. The survivors are 2 and 3. If both endpoints wear 2, it is enough
that one of them guesses 2. The challenge is deciding who gets which survivor.
Sending the even survivor to the first endpoint always fails on some reversed
inputs, just as in the two-halves experiment.

I considered several ways around that difficulty before returning to the circle.

* Pair the palette and mark one empty pair. With three pairs and two hats in
  the first pair, two pairs are empty. This guarantees two legal guesses but
  leaves the choice of pair and its orientation unresolved. Reversing the
  actual endpoints again defeats a fixed order within the chosen pair.
* Remove a clique player and reserve a colour determined by that player's hat.
  If the player sees 1 and 2, either could be the reserved signal. Nothing
  identifies which preimage the player should announce.
* Try to make each guess a permutation along each line where just one clique
  hat changes. For example the cycle 0 → 1 → 2 → 3 → 0 uses every output
  once. Coordinating these permutations in many directions is an ordered
  design problem. I found no general construction from that approach.
* Try to shift a fractional matching after swapping two endpoint roles.
  Averaging two strategies can allocate half a unit each to guesses 0 and 1
  on the same view. Converting that to one guess still needs a proof
  that enough views exist simultaneously. I did not establish it.

### 7 · Give the first endpoint the shorter clockwise gap

I compared distances between the two surviving openings. Give the first
endpoint the opening followed by the shorter gap. If the gaps tie, give it
the smaller label. For the word “()((” this gives (2,3). Counting the hits
for each possible ordered pair gave enough in the small tests. I then ran
an actual maximum matching on the remaining sets, for k from 1 through 9,
testing all ordered pairs for even k and using rotations for odd k.
All passed. This still gave no rule for an arbitrary k.

**Key concept · Parenthesis reduction**

Read left to right with a stack of available opening brackets.<br>
Each closing bracket consumes the latest opening if one is available.<br>
Otherwise record an unmatched close. The surviving word is closes followed by opens.<br>
For example “)(()” leaves “)(”. A balanced word leaves nothing.<br>
Changing the last free close to an open is reversible, by changing the first free open back.<br>
This is the operation that gives distinct views after one deletion.

### 8 · Where the straightforward circle rule breaks

Start reading after the first actual endpoint a and omit the other endpoint b.
If the resulting word is balanced and b is inserted early, a gets the short
gap and wins. If b is very late the roles can switch. With k = 1, a = 0,
b = 3 and the clique using 2, the residual word on (1,2) is “()”. Inserting 3
leaves 0 and 3, guessed in order (3,0). Neither endpoint wins, and there is
no unmatched close to delete. Rotating a word by one place fixes this
example but can ruin a previously balanced prefix. I needed a different
rule in the long-gap case.

### 9 · Three blocks and the exceptional rectangle

I first split the word at the endpoints. I then split the long interval
again so that its first block has odd length. Record the number of free
closes and opens in each block. Changing the last free close in one block
moves one step in a three-dimensional grid. A fixed number of used colours
picks out a flat slice through that grid. The ordinary deletion only needs
repair when the middle block's free length equals the sum of the others.

For free lengths (1,2,1) the middle coordinate is 2 minus the other two.
The four points of the slice can be drawn as a square with coordinates
(0,0), (0,1), (1,0), (1,1). Move (1,1) to (1,0) by deleting in the last
block, leave (1,0) to the second endpoint, and delete in the middle block
at the other two points. The resulting three views are different. The same
path around a rectangle works at any size. Odd length ensures there is a
column numbered 1. This was the missing step.

**Key concept · Why a rectangle helps**

At the exceptional sizes the three counts satisfy x + y + z = j, with j = i + r.<br>
Every choice of x between 0 and i and z between 0 and r gives a valid y.<br>
After a deletion, the corner (i,r) disappears because it would require y = −1.<br>
Following a path from that corner moves the missing view to a chosen location.<br>
For i = 3 and r = 2 the path is (3,2) → (3,1) → (3,0) → (2,0) → (1,0).<br>
Everything off the path keeps its two coordinates by deleting in the middle.

Here is that last example drawn on the grid. An arrow moves to the output
view. A dot stays put by deleting in the middle block. The star is the one
point left for vertex 1 to handle.

```text
             x
         0   1   2   3
  z = 2  ·   ·   ·   ↓
  z = 1  ·   ·   ·   ↓
  z = 0  ·   ★   ←   ←
```

Try decoding the view at (2,0). The arrow leading into it comes from
(3,0). This tells the player to undo a deletion in the first block.
In contrast, (0,2) has no incoming arrow, so the player looks for the
first free opening in the middle block.

**Map.** I now have a candidate general argument for both bounds. I am testing
the actual deletion rule independently. The next verification issue is to
show that two different original sets can never give the same view.

### 10 · Trying to break the construction

I wrote a second checker using sets, independent of the SAT formulation.
It tries every ordered pair of endpoint colours for every clique colour set
and rejects a repeated deletion view. With four vertices, it checks 240 cases
instead of 480, since swapping the two clique colours does not change the
set and just moves the responsibility for the deleted colour to another player.
It passed through n = 10, including 4,375,800 set cases at n = 10 alone.
The proof in README.md explains the potentially dangerous cases, including
an empty last block, even k, opposite colours and both endpoint orders.
The proof is on paper at this point. Lean verification is still to come.

### 11 · Lean can reverse the deletion

The first verified component is `HatGuessing/Words.lean`. The two counts
of free brackets suffice. For example, putting signature (1,3) before (2,1)
cancels two pairs and leaves (1,2). I proved the concatenation formula,
the count of used colours, and how to split at a surviving bracket.
The lemma `delete_close` proves that one can recover the deleted colour from
the smaller set, even if a block starts with unmatched closes.

**Lean notes · Structural induction**

A list is empty or consists of a first item and a shorter list.<br>
Induction gives the statement for that shorter list as a hypothesis.<br>
For example, adding a close to the front adds exactly one free close.<br>
Adding an open requires checking whether the tail can consume it.<br>
Lean's arithmetic tactic `omega` can handle the resulting natural-number cases.<br>
The precise list split took more work than the arithmetic, because deleting a colour<br>
from a set changes every occurrence unless the list is proved duplicate-free.

**Map.** Word arithmetic and the single-block inverse are checked. The
circular rule, the three-block inverse and the graph statement remain.

### 12 · There really are just two candidates

Lean now proves existence and uniqueness up to swapping of the two survivors.
For the word `)(((`, the initial close cancels the last
of the three opens across the seam. The two middle positions remain. Cutting
immediately before a different unused colour would put a matching close in
the tail, which rules it out. This is how I proved uniqueness in
`HatGuessing/Circle.lean`, without having to formalize every cancellation order.

**Lean notes · Cyclic order**

Lean represents the circle as a list and a relation saying one list rotates to another.<br>
For example [2,3,0,1] is a rotation of [0,1,2,3].<br>
Distinct labels make the rotation starting at 2 unique.<br>
With that observation, it is possible to compare two proposed pairs at the same cut.<br>
The choice operator picks a witness, and the uniqueness proof fixes what that witness means.<br>
Getting the list concatenations in exactly the right order took most of the effort.

**Map.** The endpoint rule and single-block inverse are verified. Next comes
the simultaneous choice among three possible blocks.

### 13 · The decoder knows which block changed

`HatGuessing/Grid.lean` checks the grid rule and the inverse that a player
can use. I initially tried to prove the last inverse without the assumption
that i is positive. Lean exposed the missing hypothesis. For instance, if
i = 0 and j = r = 1, the points (x,y,z) = (0,0,1) and (0,1,0) can both
move to (0,0,0). The intended endpoint of the path, (1,0), does not even
exist. In the actual construction i is positive because L has odd length.
Adding that already justified hypothesis made the proof work.

**Lean notes.** The computer checks the inverse in three separate lemmas.
It tests the possible predecessor signatures, then uses the single-block
inverse proved earlier. The physical locations of the colours matter here.
I used the absence of repetitions in the concatenated list to show that a
colour change in one block leaves the other two untouched.

**Map.** All three inverse rules and the classification of the two cases
without a deletion are verified. Next I need to prove that an endpoint is
correct in each of those two cases and assemble a single strategy.

### 14 · Joining the cases

The theorem `HatMatching.set_strategy` now checks for an arbitrary finite
palette listed without repetitions. The endpoints have one common rule
f(S) returning two guesses. The clique gets a rule g(a,b,T). For example,
if S = {2,4,5} and the matching erases 4, the player who sees {2,5}
besides the two labelled endpoints gets 4 from g. No player needs to see S
and T simultaneously.

**Lean notes.** The quantifier order matters. Choosing g after seeing S
would let it depend on the missing colour. I first proved that for each
a,b there exists one function working for *all* legal S. Only then did I
collect those functions into a single g. The short and long gap proofs
reuse the same two lemmas about a free opening in a prefix or suffix.

**Map.** The general combinatorial strategy on sets is verified. Converting
sets to the neighbour functions in the question, proving the upper bound
and taking the supremum are still outstanding.

### 15 · Turning an observation into a legal guess

`HatGuessing/Lower.lean` verifies the winning strategy on any graph with the
stated adjacency relation. Each vertex receives a function defined only on
its neighbours. I extend it by a dummy colour, then prove that every lookup
used by the rule is visible. On the path with colours (0,0,1), for example,
the centre sees the two zeroes separately and the set of other clique hats
is empty. Replacing the invisible entry of its view by any dummy value has
no effect on that information.

**Lean notes · Finite types**

An element of `Fin k` contains a number and a proof that it is below k.<br>
The map from a clique index to its actual vertex sends 0 to 2, 1 to 3, and so on.<br>
To show it never hits an endpoint, I compared the underlying numbers.<br>
Properness then gives injectivity of the colour list on the clique.<br>
This is what makes deleting a vertex exactly the same as erasing one colour.<br>
Lean also checks that the rule is total on impossible observations.

**Map.** Lean now checks the lower bound for every k ≥ 1 under the exact
adjacency condition. I still need the counting upper bound, specialization
to the given graph, the supremum and the final axiom audit.

### 16 · Counting without probabilities

The probability proof is short, but I chose a counting proof in Lean.
Give the endpoints a shared slot and each clique vertex a separate slot.
Pick a correct player in every assignment. There are at least k + 3 ways
to refill that player's slot when the palette is too large. Send the original
assignment and a refill index to the changed assignment and the player's name.
The original can be recovered because that player's unchanged view tells
us the original correct guess. The changed colour then tells us the index.

For k = 1 and q = 5 there are 5 × 4 = 20 assignments to two different slots.
There are four refills for a selected slot. The proposed encoding would fit
80 inputs into 20 × 3 = 60 outputs. That is impossible.

**Key concept · Pigeonhole principle**

An injection never sends two distinct inputs to the same output.<br>
An injection between finite sets therefore requires at least as many outputs.<br>
Two distinguishable balls cannot each occupy their own box if there is just one.<br>
The subtlety above is proving recoverability even when the selected winner changes.<br>
Recording the name of the original winner fixes that.<br>
The new assignment need not have the same winning player.

**Lean notes.** I represented the assignments as injective maps, written
with the hooked arrow ↪. Lean checks that replacing the shared slot changes
both endpoint hats together and cannot affect any neighbour visible to
the selected winner. The size comparison then uses only products of
finite cardinalities, with no division or probability library.

**Map.** The lower and upper inequalities are checked generically. The
remaining tasks are their exact specialization, supremum and axiom audit.

### 17 · Testing a player with only local information

I implemented `play.py` so that each clique player computes a guess from
the two endpoints and the *other* clique hats. It never consults a hidden
hat. On input 0 4 1 5 the guesses are 2 3 2 5, so vertex 3 wins. On input
0 4 1 2 the guesses are 3 4 3 5. This time vertex 1 wins at the place where
the exceptional path ends. The README works through both examples.

The independent checker now compares the direct decoder with every required
deletion through n = 10. I also ran the player on all labelled proper
colourings at n = 3, 4 and 5, including all 8,400 at n = 5. These checks
passed. They test the Python implementation, which is not an assumption
of the Lean proof.

**Lean notes.** The exact target produced its compiled object. I also
compared the source with the pinned file, ignoring only the two additional
imports, the answer body and the proof. I am verifying the full Lake build
and the assumptions used by the final declaration separately.

### 18 · Reaching the exact theorem

In [HatGuessing.lean](HatGuessing.lean) I wrote the number of vertices as
k + 2. The assumption n ≥ 3 ensures k ≥ 1. I specialized both bounds to
the literal graph from the question. The set W of winning palette sizes
contains 2k + 2, and every member is at most 2k + 2. This gives both a
greatest element and an explicit upper bound. For n = 4 the same calculation
puts 6 in W and excludes every integer from 7 onwards.

**Key concept · Supremum**

The supremum of a set is its least upper bound.<br>
For example, the set {2,4,6} has upper bounds 6, 7, 8 and so on.<br>
Its supremum is 6. Here that bound is also a member, so it is a maximum.<br>
In the real numbers a supremum need not be attained, as with (0,1).<br>
Lean's supremum operation on natural numbers is defined even on unbounded sets.<br>
To use the expected order properties I explicitly supplied boundedness and a member.

**Lean notes · Reading the axiom audit**

The complete Lake build passed, and `#print axioms` lists three standard assumptions.<br>
`propext` identifies logically equivalent propositions.<br>
`Classical.choice` selects a witness from an existence proof, as for the endpoint rule.<br>
`Quot.sound` identifies representatives declared equivalent in a quotient.<br>
For example, fraction pairs (1,2) and (2,4) can represent the same rational number.<br>
The list contains no placeholder axiom and no native decision procedure is used.<br>
This audit concerns the named theorem, even though its upstream library stores open questions.

**Final map.** All sizes n ≥ 3 are covered. The independent small-case tables
helped identify the pattern, and the formal proof works for a variable n.
The search for earlier claims was time-limited, so the result does not by
itself establish historical priority.

### 19 · Checking the verifier's inputs

A proof that compiles may depend on a stale file, so I rebuilt the committed
project in a second checkout with no local build directory. I reused the
pinned dependency packages and ran the cache command before building. The
new audit matched the saved text exactly. Lean's `leanchecker` also replayed
the seven project modules successfully.

**Key concept · Kernel replay**

A tactic is a program that tries to construct a proof term.<br>
For example, `omega` can construct a proof that x + 1 > x for a natural number x.<br>
The kernel checks the resulting term against its claimed type.<br>
Replay checks the compiled declarations again in the environment of their imports.<br>
It is a second pass with Lean's kernel, not an independent mathematical referee.<br>
The source comparison serves a different purpose. It checks which question was answered.

I also tested the circular guesses by a different calculation. Start after
each unused colour and keep a running total, adding one for an open and
subtracting one for a close. A survivor never goes below zero. For the word
`()((`, starting after 0 encounters a close immediately, while starting
after 2 gives the totals 1, 2, 1. The check agreed with the stack implementation
in all the set cases through n = 10.

Finally I combined the six supporting modules and the target into a single
file with the original library import. Lean accepted that version and
reported exactly the same three assumptions. This is a useful safeguard
against accidental dependence on imports from a different local project.

### 20 · Building the exact upstream module

Could someone start with the original library and use just our one file?
For example, if the proof secretly needed a local file called
`HatGuessing/Lower.lean`, a build in our own project could succeed while
a reader with only the replacement file would see a missing import.
I tested this in a fresh clone at `a951c5b`. I copied only the standalone
file, fetched the Mathlib cache and built the original module by name.

**Lean notes · Checking what a reader imports**

Lean stores the results of a successful build in a compiled file called an `.olean`.<br>
An import lets a new Lean process use the declarations in that file.<br>
For example, I imported `FormalConjectures.Arxiv.«2603.04909».ProperHatGuessing`
and asked for the assumptions of the theorem in entry 18.<br>
The new process reported the same three axioms as before.<br>
The build also flagged the old “open” label, which I kept to preserve the question's metadata.<br>
The [verification log](UPSTREAM_CHECK.md) records the warnings and the one-file diff.
