# Arithmetic Kakeya: the exponent 1.6722837

There is a fixed finite set $R$ of rational slopes, none equal to $-1$, such that for every finite set $E$ of pairs of real numbers

```math
\boxed{\lvert\lbrace x-y:(x,y)\in E\rbrace\rvert\le\max_{r\in R}\,\lvert\lbrace x+ry:(x,y)\in E\rbrace\rvert^{1.6722837}}.
```

The left side counts the differences of the pairs, and each set on the right is the shadow of $E$ seen along one slope. The same holds for finite sets of integer pairs with the integer directions $(q,a)$ of the slopes $a/q$, none of them parallel to $(1,-1)$. This is the arithmetic Kakeya inequality of Katz and Tao with exponent $9001305207589498057524462501128/5382642501344198509511937369747\approx1.67228368$. The slopes are $1/(M+1+t)-1$ for all rationals $t$ whose numerator and denominator are at most a fixed, very large integer $M$.

Katz and Tao conjectured that every exponent above $1$ works with suitably many slopes. Their own exponent, from 2002, is $1.6751308\ldots$, the largest root of $x^3-4x+2$. [Epoch AI](https://epoch.ai/frontiermath/open-problems/arithmetic-kakeya) lists the question as a FrontierMath open problem and asks for a certificate in its own finite format with exponent at most $1.675$. The proof here is an entropy proof and is not in that format.

**Prior work.** The arithmetic Kakeya conjecture and the exponent $1.67513$ are from N. H. Katz and T. Tao, [New bounds for Kakeya problems](https://arxiv.org/abs/math/0102135) (2002), Theorem 4.1. [Green and Ruzsa (2017)](https://arxiv.org/abs/1712.02108) discuss the conjecture and its variants, and [Tao (2025)](https://arxiv.org/abs/2511.15135) defines the sum-difference exponent used here. [Cinna Davis and collaborators](https://github.com/1337isnot1337/solved-conjectures/tree/77db719ac21bf1eb4dfcf9634c3c79864dc99934/results/arithmetic-kakeya) were the first to claim an exponent below the Katz–Tao root, by about $10^{-24000}$, with a written proof and no explicit set of slopes (11 December 2026). [Yu Masumoto](https://github.com/masmt555/arithmetic-kakeya-bound/blob/932795211dbb03efa0db9c02c7b8d4563406daaf/MANUSCRIPT.md) gave the exponent $1.67244213751$ with an explicit set of slopes on 16 December 2026, and $1.672442092$ in a [follow-up](https://github.com/masmt555/arithmetic-kakeya-bound/blob/932795211dbb03efa0db9c02c7b8d4563406daaf/finite-directions-167244209/PAPER.md). This proof starts from Masumoto's induction and uses his sample method, his fourth line and his redraw through a single value. Part VII uses the seven-pair coupling of [Rahim Iqbal](https://github.com/abdulrahimiqbal/verified-world-records/blob/00d4e4acac99c86358b61959a5b7b0019b10a453/examples/c3b_katz_tao/PROOF.md), and Part I, §4 a hashing argument that Masumoto credits to [Pohoata and Zakharov](https://arxiv.org/abs/2411.13395). The corner is that of Katz and Tao, and the use of conditional laws follows Davis and collaborators. On 24 December 2026 [Mark Watson](https://github.com/mkwatson/arithmetic-kakeya/blob/24804e94b0226b6e6687a8cd78efc029fe5aa821/README.md) published a Lean proof of the weaker exponent $4772/2849\approx1.674974$. As far as I know, this result is new. A search on 25 December 2026 of arXiv, Zenodo, Palomar, Tao's list of optimization constants, Epoch AI's page and GitHub found no exponent below Masumoto's for this question.

**Status.** Lean checks every step of the proof. Apart from Lean, the proof has been read only by AI. No human mathematician has checked it yet.

## How the proof works

The proof works with random variables instead of sets. For a random pair $(X,Y)$ with finitely many values it shows
```math
H(X-Y)\le1.6722837\,\max_{r\in R}H(X+rY),
```
where $H$ is Shannon entropy. Taking $(X,Y)$ uniform on one pair for each difference gives the bound for sets.

Katz and Tao's argument draws three random lines that meet in pairs, a corner, and compares the entropies of the points where they meet. Masumoto turned this into a finite induction in which each round improves a few linear inequalities between entropies. Part I adds a new step that reuses one cheap point of a line in the next corner, and runs twelve rounds of it. Parts II to VI add five more inequalities of this kind, each with its own coefficients. Part VII proves a weighted inequality, $12H(a,b)\le9H(a)+9H(b)+4H(a+b)$ when the difference $a-b$ determines the pair, and lists 568 steps, each of which derives new coefficients from earlier ones. The last two steps give the fraction above. The written proof is in [PROOF.md](PROOF.md), an overview with links to its seven parts.

## What Lean proves

All names below are in the namespace `AK`. The sets are Mathlib's `Finset`s, and `1.6722837` is the real number $16722837/10^7$.

| Lean result | Statement |
|---|---|
| [`real_theorem`](ArithmeticKakeya/Main.lean) | `RealStatement`: some finite set of rational slopes, not containing $-1$, gives the bound above for every finite set of pairs of reals |
| [`integer_theorem`](ArithmeticKakeya/Main.lean) | `IntegerStatement`: the same for finite sets of integer pairs and a finite set of integer directions $v$ with $v_1+v_2\ne0$ |
| [`real_bound`](ArithmeticKakeya/Main.lean), [`integer_bound`](ArithmeticKakeya/Main.lean) | The same bounds with the slopes `slopes` and the directions `directions` written out |
| [`entropy_bound`](ArithmeticKakeya/Main.lean) | The entropy form for every finitely supported joint law of real $X,Y$ |
| [`kakeya_cert_exact`](ArithmeticKakeya/CertFinal.lean) | The entropy form with the exact fraction |
| [`cert_check`](ArithmeticKakeya/CertFinal.lean) | The kernel checks all 568 steps of Part VII with exact rational arithmetic |
| [`weighted_W2c`](ArithmeticKakeya/Weighted.lean) | The weighted inequality (W2) of Part VII, under any common condition |
| [`kakeya_finite`](ArithmeticKakeya/FiniteFinal.lean), [`kakeya_hom`](ArithmeticKakeya/HomFinal.lean), [`kakeya_nested`](ArithmeticKakeya/NestedFinal.lean) | The bounds $1.672398086$ and $1.672366707$ of Part I and $1.67236638$ of Part II |
| [`kakeya_partA`](ArithmeticKakeya/PartAFinal.lean) | Masumoto's bound $1.6724426310857480$ from his induction alone, which this proof starts from |

A reader only has to check the statement, not the proof. It is in [Statement.lean](ArithmeticKakeya/Statement.lean): `RealStatement` and `IntegerStatement`, which use only Mathlib. [Audit.lean](Audit.lean) prints them, the main results and their axioms, and [AXIOMS.txt](AXIOMS.txt) is its output. Only `propext`, `Classical.choice` and `Quot.sound` occur. There is no `sorry` and no `native_decide`.

In Lean the bound $M$ on the numerators and denominators of the times $t$ is $Q_{28214}(0)$, where $Q$ is the recursion of Part I, §3. This is below $2^{2^{80000}}$. The written proof states the theorem with its own bound $P_{\ast}=2^{2^{131328}}$ and counts heights in its own way. Lean keeps its own count of heights and exceptional times, so its set of slopes is a different one of the same kind. The entropy forms use the finite laws of [FinDist.lean](ArithmeticKakeya/FinDist.lean), the same file as in [katz-tao-four-slopes](../katz-tao-four-slopes/).

## Files

| File | Lines | Part of the proof |
|---|---:|---|
| [Statement.lean](ArithmeticKakeya/Statement.lean) | 28 | The two statements, in Mathlib's own terms |
| [Main.lean](ArithmeticKakeya/Main.lean) | 186 | The fixed slopes and directions, the entropy form, and the proofs of the two statements |
| [FinDist](ArithmeticKakeya/FinDist.lean), [Cond](ArithmeticKakeya/Cond.lean), [Glue](ArithmeticKakeya/Glue.lean), [Pw](ArithmeticKakeya/Pw.lean), [Heights](ArithmeticKakeya/Heights.lean), [Sep](ArithmeticKakeya/Sep.lean) | 1325 | Finitely supported laws, Shannon entropy, conditional entropy, gluing along equal laws, independent copies, heights of rationals and the finite time sets, separating linear maps |
| [HashCount](ArithmeticKakeya/HashCount.lean), [Hash](ArithmeticKakeya/Hash.lean), [NHash](ArithmeticKakeya/NHash.lean), [Table](ArithmeticKakeya/Table.lean) | 806 | Part I, §2 and §4(b): the table that turns any pair into a graph, and the collision argument with random linear maps over a prime field |
| [Defs](ArithmeticKakeya/Defs.lean), [Base](ArithmeticKakeya/Base.lean), [Three](ArithmeticKakeya/Three.lean), [CornerAlg](ArithmeticKakeya/CornerAlg.lean), [CornerFacts](ArithmeticKakeya/CornerFacts.lean), [CornerChoice](ArithmeticKakeya/CornerChoice.lean), [Corner](ArithmeticKakeya/Corner.lean), [OutStep](ArithmeticKakeya/OutStep.lean), [ObsStep](ArithmeticKakeya/ObsStep.lean), [RowCommon](ArithmeticKakeya/RowCommon.lean), [Row0Step](ArithmeticKakeya/Row0Step.lean), [Row1Step](ArithmeticKakeya/Row1Step.lean), [Row2Step](ArithmeticKakeya/Row2Step.lean), [Second12](ArithmeticKakeya/Second12.lean), [Transfer](ArithmeticKakeya/Transfer.lean) | 2559 | Part I, §§2–3: the three claims of the induction, the corner, the minimizing triple, the scalar output, the observation and the three rows |
| [Numerics](ArithmeticKakeya/Numerics.lean), [Check](ArithmeticKakeya/Check.lean), [PartA](ArithmeticKakeya/PartA.lean), [PartAFinal](ArithmeticKakeya/PartAFinal.lean) | 321 | Part I, §3: the ordinary rounds, checked exactly (all 53 rounds of Masumoto, of which the proof uses 44), and his bound 1.6724426 as a theorem |
| [Samples](ArithmeticKakeya/Samples.lean), [SamplesC](ArithmeticKakeya/SamplesC.lean), [SampleRules](ArithmeticKakeya/SampleRules.lean), [Ineq14](ArithmeticKakeya/Ineq14.lean), [Hom](ArithmeticKakeya/Hom.lean) | 1335 | Part I, §4: the sample bounds (13) and (15) and the limit inequality (14) |
| [Defs2](ArithmeticKakeya/Defs2.lean), [SeedB](ArithmeticKakeya/SeedB.lean), [SeedC](ArithmeticKakeya/SeedC.lean), [PairE](ArithmeticKakeya/PairE.lean), [PairInner](ArithmeticKakeya/PairInner.lean), [ShiftFG](ArithmeticKakeya/ShiftFG.lean), [OuterH](ArithmeticKakeya/OuterH.lean), [PairAlg](ArithmeticKakeya/PairAlg.lean), [PairJ](ArithmeticKakeya/PairJ.lean), [HtExtra](ArithmeticKakeya/HtExtra.lean), [CornerG](ArithmeticKakeya/CornerG.lean), [CornerOut](ArithmeticKakeya/CornerOut.lean), [CornerPack](ArithmeticKakeya/CornerPack.lean) | 1891 | Part I, §§5–8: claims (B) and (C), two copies over the selected point, the shift and its costs, the inequality (I) and the update |
| [Step2](ArithmeticKakeya/Step2.lean), [Check2](ArithmeticKakeya/Check2.lean), [PartB](ArithmeticKakeya/PartB.lean), [FiniteFinal](ArithmeticKakeya/FiniteFinal.lean), [Step3](ArithmeticKakeya/Step3.lean), [Check3](ArithmeticKakeya/Check3.lean), [PartC](ArithmeticKakeya/PartC.lean), [HomFinal](ArithmeticKakeya/HomFinal.lean) | 1291 | Part I, §§9–10: twelve rounds with each sample rule, checked exactly; the bounds 1.672398086 and 1.672366707 |
| [NCopies](ArithmeticKakeya/NCopies.lean), [NGraph](ArithmeticKakeya/NGraph.lean), [NRec](ArithmeticKakeya/NRec.lean), [NLift](ArithmeticKakeya/NLift.lean), [NBasic](ArithmeticKakeya/NBasic.lean), [NRule](ArithmeticKakeya/NRule.lean), [NFix](ArithmeticKakeya/NFix.lean), [CheckN](ArithmeticKakeya/CheckN.lean), [Step4](ArithmeticKakeya/Step4.lean), [Check4](ArithmeticKakeya/Check4.lean), [PartD](ArithmeticKakeya/PartD.lean), [NestedFinal](ArithmeticKakeya/NestedFinal.lean) | 2838 | Part II: the signed sample inequality (N1), its passage to arbitrary pairs, (N5)–(N7), and twelve rounds with (N7); the bound 1.67236638 |
| [CornerR](ArithmeticKakeya/CornerR.lean), [RetainC](ArithmeticKakeya/RetainC.lean), [PairR](ArithmeticKakeya/PairR.lean), [Retain](ArithmeticKakeya/Retain.lean) | 831 | Part III: the direction readout and the price (C5), and the instruction **retain** |
| [ZC](ArithmeticKakeya/ZC.lean), [ObsI](ArithmeticKakeya/ObsI.lean), [Renew0](ArithmeticKakeya/Renew0.lean), [Renew2](ArithmeticKakeya/Renew2.lean), [RowMono](ArithmeticKakeya/RowMono.lean), [Shift](ArithmeticKakeya/Shift.lean) | 877 | Part IV: the claim (S1) with an overlap saving, and the instructions **obs**, **beta**, **renew0**–**renew2** and **shift** |
| [Marked](ArithmeticKakeya/Marked.lean), [CrossEnt](ArithmeticKakeya/CrossEnt.lean), [Line1](ArithmeticKakeya/Line1.lean), [Cross](ArithmeticKakeya/Cross.lean), [PairD](ArithmeticKakeya/PairD.lean) | 984 | Part V: the marked comparison (R2), the instruction **cross**, and **shift** with a marked point |
| [Double1](ArithmeticKakeya/Double1.lean), [DoubleBad](ArithmeticKakeya/DoubleBad.lean), [DoubleZ](ArithmeticKakeya/DoubleZ.lean), [Mid](ArithmeticKakeya/Mid.lean), [Stage](ArithmeticKakeya/Stage.lean), [DoubleStage](ArithmeticKakeya/DoubleStage.lean), [DoubleAux](ArithmeticKakeya/DoubleAux.lean), [DoubleMain](ArithmeticKakeya/DoubleMain.lean), [DoubleFinal](ArithmeticKakeya/DoubleFinal.lean) | 1459 | Part VI: the instruction **double**, (D3)–(D11) and the heights of §7 |
| [Weighted.lean](ArithmeticKakeya/Weighted.lean) | 435 | Part VII, §2: the weighted inequality (W2) |
| [CertDefs](ArithmeticKakeya/CertDefs.lean), [CertRules](ArithmeticKakeya/CertRules.lean), [CertRules2](ArithmeticKakeya/CertRules2.lean), [CertSound](ArithmeticKakeya/CertSound.lean) | 959 | Part VII, §3: what each instruction asserts, the check of one instruction, and its soundness |
| [CertData.lean](ArithmeticKakeya/CertData.lean) | 577 | Part VII, §3 (generated): the 568 instructions |
| [CertFinal.lean](ArithmeticKakeya/CertFinal.lean) | 97 | Part VII, §4: the kernel checks all 568 instructions; the bound with the exact fraction |

Each step of the written proof is proved once for any law, and then used by the steps after it. The rounds of Parts I and II and the 568 steps of Part VII are lists of rational numbers. Lean checks every condition on them by exact arithmetic in the kernel (`decide +kernel`), and theorems turn each checked step into an entropy inequality.

## Reproduce

From this directory, with Lean and Lake available through elan, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The build takes about seven to eight minutes on four cores after the Mathlib cache is downloaded, and needs up to 9 GB of memory. To replay every module with the kernel, run

```sh
for f in ArithmeticKakeya/*.lean; do lake env leanchecker ArithmeticKakeya.$(basename "$f" .lean); done
```

The 568 steps of Part VII are in [scripts/certificate-568.json](scripts/certificate-568.json). [scripts/gen_certdata.py](scripts/gen_certdata.py) writes them into Lean, and `python3 scripts/gen_certdata.py ArithmeticKakeya/CertData.lean` reproduces that file byte for byte. The script needs only Python 3 and need not be trusted, because Lean checks every step.

The project pins Lean 4.37.1 in [lean-toolchain](lean-toolchain) and Mathlib v4.37.1, commit [58f6e1a](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), in [lake-manifest.json](lake-manifest.json).

## Who did what

Tomasz Hoogendijk chose this problem from an AI-generated shortlist, directed the project, asked the run to go on after it had stopped short of Masumoto's bound, and decided to publish the result. Claude (Anthropic) proposed the problem while scouting and wrote the prompt. ChatGPT (OpenAI) found the proof and wrote the list of 568 steps. Separate Claude readings found no gap and replayed the list, and Claude wrote the Lean proof, the script and this page.
