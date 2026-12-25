# The arithmetic Kakeya exponent 1.6722837

_The Lean files in this folder check every step. The [README](README.md) says who did what. The proof has seven parts, each on its own page, and each part builds on the ones before it. Small edits to the original text are listed at the end._

## The statement

For a finite set $R$ of rational numbers with $-1\notin R$, let $\mathrm{SD}(R;-1)$ be the least $\beta$ such that
```math
H(X-Y)\le\beta\max_{r\in R}H(X+rY)
```
for every pair $X,Y$ of real random variables with finite support, where $H$ is Shannon entropy. This is the sum-difference exponent of [Tao (2025)](https://arxiv.org/abs/2511.15135). Taking $(X,Y)$ uniform on one pair for each difference of a finite set $G$ of pairs turns such a bound into one for sets:
```math
\lvert\lbrace a-b:(a,b)\in G\rbrace\rvert\le\max_{r\in R}\lvert\lbrace a+rb:(a,b)\in G\rbrace\rvert^{\beta}.\qquad\text{(AK}(\beta)\text{)}
```
For slopes $r=a/q$ this is the arithmetic Kakeya inequality of Katz and Tao with the directions $(q,a)$, none of them parallel to $(1,-1)$.

**Theorem.** Put $P_{\ast}=2^{2^{131328}}$ and let $R$ be the set of slopes $1/(P_{\ast}+1+a/q)-1$ for all reduced fractions $a/q$ with $\lvert a\rvert\le P_{\ast}$ and $1\le q\le P_{\ast}$. Then
```math
\mathrm{SD}(R;-1)\le\frac{9001305207589498057524462501128}{5382642501344198509511937369747}=1.67228367950\ldots\lt 1.6722837 ,
```
and $\mathrm{AK}(\beta)$ holds with this exponent and these slopes.

Katz and Tao proved the exponent $1.67513\ldots$, the largest root of $x^3-4x+2$. Part VII, §1 states the theorem again, and §4 there returns to sets.

**Lean.** Lean proves the same fraction with the same kind of slope set, but with its own bookkeeping of heights. Its bound $M$ on the numerators and denominators is $Q_{28214}(0)$, where $Q$ is the recursion of Part I, §3. This number is below $2^{2^{80000}}$ and so smaller than $P_{\ast}$. The [README](README.md) gives the Lean statements.

## The parts

| Part | What it proves | Bound |
|---|---|---:|
| [I. Two copies at a selected point](proof/part-1.md) | Masumoto's induction written out, his sample method for arbitrary pairs, and twelve rounds of a new step that puts the selected point into the noise | 1.672366707 |
| [II. Reusing the sample inequality inside itself](proof/part-2.md) | A signed sample inequality for arbitrary pairs, used inside its own proof, in place of the sample rules of Part I | 1.67236638 |
| [III. Redrawing the original outer line at the second cut](proof/part-3.md) | A second price for the observation, using the direction row | |
| [IV. Choosing separate inequalities for the two uses of a pair](proof/part-4.md) | The steps of Parts I to III as instructions with their own coefficients, and one finite list of heights for all of them | |
| [V. Keeping the same marked time through successive corners](proof/part-5.md) | A comparison with one marked time, and the instruction **cross** | |
| [VI. Two special readings of the same mixed sum](proof/part-6.md) | The instruction **double**, which uses the marked point on two lines | |
| [VII. A weighted midpoint and the final certificate](proof/part-7.md) | The weighted inequality $12h\le9(A+B)+4S$, a list of 568 instructions, and the return to sets | 1.6722837 |

Parts III to VI each add one new step. Their bounds are reached only by the list of 568 instructions in Part VII.

## Edits for this page

* The mathematics is written for GitHub. The seven original files are split into the seven pages of Parts I to VII, with a part number in each title. This overview was written for this page. References to the other files are written as parts, with links.
* The status labels of the original files and the lines about drafts and review are left out, together with links to working files that are not published here: programs, their output, the journal and the list of sources. The credits in that list are in the [README](README.md). Where the original said that programs or files check a calculation, the text now says that exact arithmetic checks it, and Lean makes these checks too.
* Each original file after the first stated its own bound, for its own height and its own list of instructions. Lean checks only the final list, so these bounds are left out: Part I's one-step variant (1.672426), and the bounds of the files that became Parts III to VI (1.672351212, 1.672350515, 1.672289182 and 1.672288155). The first section of each of Parts III to VI is rewritten as a short summary of what the part adds and what it uses, with the credits of the original. The closing sections on computations, certificates and replays are left out, and so are, in Part III, the ranges of §5, which Part IV, §5 gives for the version used, and the closing calculation after (C7).
* Part VI is the original file on the instruction **double** with the changes of the last file made in place, as that file asked: the three-projection input (D2) is now (W2) of Part VII instead of an earlier inequality of Iqbal with weights 67, 46 and 30, which changes the coefficients $A_1$ and $u$ in §4, the length $N_0=1400$ and the bound $\theta\le49/50$ in §6, and the heights in §7.
* Part VII keeps the statement and §2 of the last file. Its §§3–4 were written for this page and describe the list of 568 instructions and the last step. The last step repeats the return to sets of the original file on **double**.
* In Part I the opening paragraph on the later files, the label legend, the sentence about the one-step variant and the reproduction notes are left out, and the reading guide is shortened. The table of §10 gives only the two checked rows, with the numbers of their sample rules. In §8 the reference to the file of sample counts and the sentence on the keys of the certificate are left out, and in §11 the sentence on the other files becomes one on the finite variant. Two sentences that asked readers to scrutinize steps now say which steps are added here.
* In Part II the closing paragraph on the certificate and its programs becomes one sentence on what the twelve steps compute. In Part III the approximate coefficients after (C3) are left out, "three times" becomes "one or more times", and "greater than 6.53" becomes "greater than 6". In Part IV the least overlap coefficient is that of the final list.
* In Part VII the paragraph on how the last file changes the earlier one becomes one sentence on credits, and a comparison of (W2) with the earlier inequality on a limiting example and the description of a file of 14 rows are left out.
