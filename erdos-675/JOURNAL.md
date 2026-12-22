> **AI disclosure:** the proof, the Lean code and this text were written by an AI (OpenAI Codex). "I"/"we" in the text refers to the AI. Tomasz Hoogendijk chose this problem from an AI-generated shortlist, directed the project and decided to publish the result. Claude (Anthropic) checked that the theorem matches the upstream statement and compiled it. This is a Lean proof of a known result, the squarefree translation variant of Erdős #675. It is not a solution of an open problem.

# Learning journal · 675

## Story so far

### 1. What must a shift preserve?

Colour each positive integer according to whether it has a repeated prime
factor. We want the first n colours to repeat after some positive shift.
At n=4 the numbers 1, 2, 3 are squarefree and 4 is not. Translating by 4
gives 5, 6, 7, 8 with exactly the same pattern. But shifting the first
five by 4 sends 5 to 9, which is divisible by 3². The example makes clear
why the known calculation for n=3 cannot by itself prove the general case.

## Key concepts

### Squarefree numbers

Every positive integer factors uniquely into primes, ignoring order.
Squarefree means that no prime occurs twice.
Thus 30 = 2 × 3 × 5 is squarefree while 12 = 2² × 3 is not.
The integer 1 is squarefree because its list of prime factors is empty.
Equivalently we test divisibility by each prime square.
That test is useful because adding a multiple of a square leaves its
remainder unchanged.

## The map

The claim check found the statement and a small case. The challenge is to
choose one shift for all positions while keeping every large prime square
out of the translated interval.

## Lean notes

The original definitions specify both directions of the equivalence.
They require a positive shift even for the empty prefix n=0.

## Milestone 2 · Designing the finite sieve

### 2. Freeze the small primes

Adding a multiple of 36 preserves divisibility by 4 and 9. But
3+36×2 = 75 acquires the divisor 25. This experiment separates two
jobs. Multiplying by the product of all small prime squares preserves
the small tests exactly. We still have to pick the multiplier so that
no large prime square spoils an originally good position.

### 3. Count multipliers instead of values

For example take M=4, a=1 and q=3. The bad multipliers through 20 are
2, 11 and 20. They all give remainder 2 upon division by 9. A first
estimate of ⌊20/9⌋ = 2 misses one of them. The integer quotients 0, 1
and 2 distinguish the hits, so increasing the bound by one works.
Counting in multiplier space keeps the main term independent of M.

| Multiplier s | 1 + 4s | Remainder of s modulo 9 | Quotient of s by 9 |
| ---: | ---: | ---: | ---: |
| 2 | 9 | 2 | 0 |
| 11 | 45 | 2 | 1 |
| 20 | 81 | 2 | 2 |

Notice which column is divided by 9. The quotient of the multiplier
labels the block. The shifted value tells us whether there is a hit.

### 4. Pay for every extra one

That correction could accumulate without a cutoff. I chose Y=2n+1
and wrote X=YB, so the sum of the main terms is at most B per position.
I also need B² to cover the translated interval. Setting B=MY+n does
both jobs. At n=1 this gives Y=3, M=36, B=109 and X=327. Even after
charging 109 for the main terms and 109 for the extra ones, 109 choices
remain guaranteed. This deliberately loose calculation avoids real limits.

### Key concept · Cancelling modulo a number

Congruence modulo d means two integers have the same remainder.
Multiplication by something coprime to d permutes those remainders.
For example multiplying by 4 modulo 9 can be undone by multiplying by 7,
since 4 × 7 leaves remainder 1.
Thus 4s and 4t having the same remainder forces s and t to agree modulo 9.
This fails with 3, since 3 × 1 and 3 × 4 agree modulo 9.
Keeping the large primes out of M makes the cancellation legitimate.

### Key concept · Telescoping with floors

A telescoping sum has terms that cancel against their neighbours.
Take X=60 and k=3. Then ⌊60/16⌋ + ⌊60/4⌋ = 18 ≤ ⌊60/3⌋ = 20.
At k=4 we get ⌊60/25⌋ + ⌊60/5⌋ = 14 ≤ ⌊60/4⌋ = 15.
Adding lets the two appearances of 15 cancel.
The proof in the README derives this inequality with integer division,
so no step assumes that rounding distributes over subtraction.

### Key concept · Union bound

With a uniformly selected multiplier, bad pairs define events.
Suppose 3 of 10 multipliers fail the first test and 4 fail the second.
At most 7 fail at least one test, even if the tests are dependent.
If two fail both, the actual union has size 5.
In this proof the deterministic count is enough.
A union strictly smaller than the sample space leaves a witness.

**Map at this stage.** The proof is complete on paper. The key Lean task
is to keep the quotient estimate, the finite sum and the endpoint
conventions consistent.

## Milestone 3 · The count in Lean

### 5. Turn a remainder argument into a finite count

For the three hits 2, 11, 20 modulo 9, the quotient map sends them to
0, 1, 2. This suggests an injection into a finite range. In Lean, equal
quotients together with the common remainder give the original number
back via `Nat.mod_add_div`. That argument and the integer telescoping
inequality checked directly.

At the next step the arithmetic tactic could not finish the sum estimate.
The proof knew that the main sum plus a nonnegative quotient was at most
B. The tactic left the quotient unconstrained in its arithmetic model.
I dropped the nonnegative summand explicitly and added the bound B−Y ≤ B
using `Nat.add_le_add`. For example 7+2 ≤ 10 and 10−3 ≤ 10 imply
7+(10−3) ≤ 20. This works even when Y=B.

### Key concept · Injections and finite unions

An injection never sends two different inputs to one output.
A finite set injecting into a set of size r has at most r elements.
For instance the map 2, 11, 20 ↦ 0, 1, 2 gives the bound 3.
Here `Finset.card_le_card_of_injOn` asks for the range and uniqueness proofs.
Then `Finset.card_biUnion_le` counts the union first over indices
and again over positions. Overlaps can only help us.

## Milestone 4 · From a good multiplier to the requested statement

For a good multiplier the forward implication is the hard direction.
We already controlled the tests for primes up to Y. Any larger prime
square dividing the shifted value would put the multiplier in the
excluded set. For example with Y=7 and q=11 the right index is k=10
because q=k+1. The reverse implication only uses the small primes.
For example if 4 divides a, then 4 still divides a+t whenever 4 divides t.
The small-prime product contains every prime square that could divide a.

### Lean notes

An interval `Ico Y B` contains Y but stops just before B. Indexing the
prime by k+1 keeps the endpoint B in the proof. A failed divisibility
test then gives an explicit witness for membership in a finite union.
The original file already declares a theorem at the desired name, so
a separate check reads the same two definitions and verifies the proof
under that name in an environment without the placeholder.

### Final map

Lean checked a finite bound on the multiplier and the exact theorem in
the isolated check. The result covers every natural n, including zero.
Finding the smallest shift is outside this variant. The union bound
intentionally forgets which failures overlap, so it cannot identify
that minimum.

### A small numerical check

As a check on the example, I enumerated all 327 candidates for n=1
with a short independent integer calculation. Of these, 296 made 1+36s
squarefree, comfortably above the guaranteed 109. The count is only an
illustration. The Lean proof quantifies over all n without sampling.

### Checking the actual import

The second check also passed when importing the full problem module and
using its definitions directly. That made the distinction between two
checks useful. In isolation we can give the theorem its original name.
With the problem imported we know that the proof fits the very predicates
used by the repository. Both axiom reports contain the same three names.

## Milestone 5 · Rebuilding and replaying the proof

I rebuilt the project from the committed sources with cached dependencies.
Both axiom reports matched. The command `lake env leanchecker -v Erdos675`
replayed the final theorem and the sieve module in Lean's kernel.

### Key concept · What a proof checker checks

A tactic helps construct evidence for a claim. The kernel checks that
the evidence really has the type of the claim. For example, two
multipliers with the same remainder need not be equal. The numbers 2
and 11 have the same remainder modulo 9. The quotient comparison is
a separate premise in the injection proof. Replaying a module checks
the stored proof terms against their types, starting with the imported
libraries. The axiom report separately tells us which assumptions these
terms depend on.

### A two-position check on the union bound

For n=2 the proof gives Y=5, M=900, B=4502 and X=22510. I checked the
count in two ways. First I enumerated the forbidden remainders for
each large prime. Then I marked all multiples of squares up to the
largest translated value, 20,259,002, and counted the failures directly.

| Event for a uniformly chosen s from 1 to 22,510 | Number of choices |
| --- | ---: |
| 1 + 900s fails | 1,120 |
| 2 + 900s fails | 1,122 |
| Both fail | 48 |
| At least one fails | 2,194 |
| Neither fails | 20,316 |

For example s=70 fails twice. We get 63,001 = 251² and
63,002 = 17² × 218. Adding the first two counts charges that multiplier
twice. Subtracting the overlap gives 1,120 + 1,122 − 48 = 2,194.
Dividing by 22,510 turns this into the usual probability formula for
a union. The proof can afford to count overlaps twice. Its guarantee
here is at least 4,502 survivors. The table illustrates the slack in
the bound and is separate from the formal proof for all n.

### Checking the original file context

I also checked the whole pinned problem file in memory. I added the
sieve import and filled the missing proof body under the existing
header. Lean accepted it with the original name and attributes.
There were warnings for four unrelated placeholders in the problem
file. The squarefree theorem still reported exactly the same three
axioms. The dependency files on disk stayed unchanged.
