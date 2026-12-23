# Two consecutive walk steps give $391/224$

_The Lean files in this folder check the bound for sets, and the entropy inequality for every pair whose difference determines it. The [README](README.md) says who did what. Small edits to the original text are listed at the end._

## Theorem

For every finite-support pair $X,Y$ in any abelian group,
```math
\boxed{224 H(X-Y)\le
108 H(X)+116 H(Y)+109 H(X+Y)+58 H(X+2Y).}\qquad\text{(1)}
```
Thus the four-slope exponent satisfies
```math
C\le\frac{391}{224}
=\frac74-\frac1{224}
=1.745535714285714\ldots .
```
The improvement comes from using the next step of a stationary walk as a second short branch. This changes its dependence on the far endpoint. Accounting for that dependence lets two consecutive losses be bounded together.

## 1. Conditional law

First suppose $X-Y$ determines the pair. Draw $A$ with law $X$. Draw $U,V$ independently given $A$ with conditional law $Y\mid X=A$. Put $Z=A+2V$. Given $(U,Z)$, independently resample $(A,V)$ as $(B,W)$. Each of $(A,U),(A,V),(B,U),(B,W)$ has the original pair law. The joint law is invariant under exchanging $(A,V)$ with $(B,W)$.

Define
```math
L=A+V-W=B+W-V,\quad J=A+U,\quad K=B+W=L+V .
```
Here $A+2V=B+2W$ and $A+B=2L$. The definition of $L$ uses only group operations. Exchanging the two sampled pairs fixes $L$, so $(V,W)$ is reversible given $L$. For any edge $(Q,Q+P)$ with this conditional law, $(L+P,Q)$ has the original law. Hence given $L$, $Q-P$ determines both $Q$ and $P$ by the original difference decoder.

Let
```math
v=H(V\mid L),\qquad c=H(A\mid V,L)=H(W\mid V,L),\qquad k=I(A;V\mid L).
```
Our local estimate is
```math
7c\le v+50k.\qquad\text{(2)}
```

## 2. A stationary walk

In Sections 2 and 3 all entropies are conditional on $L$. Start with $Z_0=V,\ Z_1=W$. Draw subsequent states using the kernel of $W$ given $V,L$ independently of the past given the current state and $L$. This is stationary because the two one-time conditional laws agree. Every state has entropy $v$, and every oriented one-step increment has entropy $c+k$. Define
```math
S_i=Z_i-Z_0,\qquad h_i=H(Z_i\mid Z_0),\qquad
a_i=H(S_i)-h_i.
```
We have $h_1=c,\ a_1=k$, and $h_i\le v$. The Markov property gives, for $i_0\lt \cdots\lt i_r$,
```math
H(Z_{i_0},\ldots,Z_{i_r})=v+\sum_{s=1}^r h_{i_s-i_{s-1}} .\qquad\text{(3)}
```
If a variable $F$ is determined by each of two tuples $I_1,I_2$, we repeatedly use
```math
H(F)+H(I_1,I_2)\le H(I_1)+H(I_2).\qquad\text{(4)}
```
This is conditional mutual information given $F$.

For a fixed $j\ge2$ put $Q=Z_1,\ C=Z_j,\ R=V-Q,\ D=C-Q$ and $T=C+R=V+D$. Applying (4) to $S_j=D-R$ with $(V,S_j)$ and $(R,D)$, whose union is equivalent to $(V,Q,C)$, gives
```math
H(S_j)+v+c+h_{j-1}
\le v+h_j+c+k+h_{j-1}+a_{j-1}.
```
Thus $a_j\le k+a_{j-1}\le jk$. Additionally,
$S_j-T=(Z_1-V)-V$ decodes the first edge, then $S_j$ recovers $C$. Hence
```math
v+c+h_{j-1}=H(S_j,T)\le h_j+a_j+H(T).\qquad\text{(5)}
```
By (4) with $(C,R),(V,D)$ we have $H(T)\le v+k+a_{j-1}$. This proves the one-step estimate
```math
h_j\ge h_{j-1}+c-2jk .\qquad\text{(6)}
```

## 3. Bound two losses together

For $j\ge3$, keep the next state $Z_2$. Put
```math
P=Z_2-Q,\quad E=V-P,\quad M=E+D=V+C-Z_2.
```
We need three estimates.

* $E-R=Q-P$ decodes $Q,P$. Together $E,R$ therefore recover $V,Q,Z_2$. By (3),
```math
H(E)\ge v+2c-H(R)=v+c-k.\qquad\text{(7)}
```
* $M=V+(C-Z_2)=C-S_2$. Use (4) with $(V,C-Z_2)$ and $(C,S_2)$. Their union is equivalent to $(V,Z_2,C)$. By (3),
```math
H(M)+v+h_2+h_{j-2}
\le v+h_{j-2}+a_{j-2}+v+h_2+a_2.
```
In particular
```math
H(M)\le v+a_2+a_{j-2}.\qquad\text{(8)}
```
* Retain $P$ when estimating $H(T)$. The two tuples $(C,R)$ and $(V,P,D)$ both determine $T$, and together recover $V,Q,Z_2,C$. As $E$ is a function of $V,P$, and $E+D=M$,
```math
\begin{aligned}
H(T)+v+2c+h_{j-2}
&\le H(C,R)+H(V,P,D)\\ &\le 2(v+c+k)+H(D\mid E)\\ &\le 2(v+c+k)+h_{j-1}+a_{j-1}+H(M)-H(E).
\end{aligned}\qquad\text{(9)}
```
The last line uses $H(D,E)=H(D,M)\le H(D)+H(M)$.

Inserting (7) and (8) into (9) yields
```math
H(T)\le v+3k+a_{j-1}+a_2+a_{j-2}+h_{j-1}-h_{j-2}-c .
```
Substitute into (5). The term $h_{j-1}$ cancels. This gives
```math
\begin{aligned}
2c+h_{j-2}-h_j
&\le 3k+a_j+a_{j-1}+a_2+a_{j-2}\\ &\le (3j+2)k .
\end{aligned}\qquad\text{(10)}
```
Use (6) at $j=2,3$ and (10) at $j=5,7$. The total loss is $(4+6+17+23)k=50k$. Since $h_1=c$ and $h_7\le v$, this proves (2). The entire argument uses a single walk of seven steps. The only needed exchange of copies is the one giving the stationary law in Section 1.

## 4. Four-projection conversion

Return to ordinary unconditioned entropies. Write
```math
\begin{gathered}
g=H(X,Y)=H(X-Y),\quad x=H(X),\quad y=H(Y),\\ s=H(X+Y),\quad t=H(X+2Y),\quad d=g-x,\\ \mathcal E=2x+2y+2s+t-4g,\qquad
\delta=s-H(A,U\mid L,V).
\end{gathered}
```
The following identities have nonnegative right sides.
```math
\begin{aligned}
\mathcal E-\delta&=I(U;Z)+I(V;K),\\ \delta-k&=I(J;L)+I(U;V\mid A,L),\\ d+k-v&=I(V;L\mid A),\\ c+d-s+\delta&=I(U;V,L\mid A).
\end{aligned}\qquad\text{(11)}
```
Indeed $H(A,U,V)=2g-x$. The conditional resampling gives
$H(A,U,V,L)=4g-2x-H(U,Z)$, since $A,U,V,L$ determine $B,W$ and $L$ is determined by the two copies. Also $H(V,L)=H(V,K)$. These prove the first identity. For the second, $J,L$ give $B-U=2L-J$, so recover $B,U$ by the difference decoder and then $A$ by subtraction. This gives $H(A,U\mid L)=H(J\mid L)$. Apply the chain rule, using $H(U\mid A)=H(V\mid A)=d$ for the last two identities.

Take (11) in order with weights $58,51,1,7$ and add $v+50k-7c$ once. We obtain $58\mathcal E+8d-7s\ge0$, which is (1).

## 5. Removing the decoder and passing to sets

Sample a table with one representative pair for each possible difference, with the original conditional law given that difference. Draw a fresh independent difference with the original difference law and evaluate the table there. The resulting pair has the original law. Given the table, the difference determines the pair. Average the proved inequality conditional on the table. The left entropy is unchanged by independence. Dropping the conditioning on each right-hand entropy can only increase it, proving (1).

For nonempty $G\subseteq A_0\times B_0$ put equal mass on one representative of each distinct difference. The left entropy is the logarithm of the number of differences. Bounding the four right-hand entropies by the logarithms of their support sizes gives
```math
|A_0-{}_G B_0|^{224}\le
|A_0|^{108}|B_0|^{116}|A_0+{}_G B_0|^{109}|A_0+{}_G 2B_0|^{58}.
```
The empty graph is immediate. Taking the maximum proves the exponent.

## Certificate and sources

The file [scripts/certificate-391.json](scripts/certificate-391.json) gives every inequality and weight for (1) on difference-injective laws: 45 conditional mutual information rows, 39 probability identities and 55 deterministic equivalences. The probability identities follow from the draws in Sections 1 and 2. The Lean file [Cert391.lean](KatzTaoFourSlopes/Cert391.lean) is generated from it and checks every row. The last table argument is given in Section 5.

The initial four pairs come from the construction of [Katz and Tao, Section 4](https://arxiv.org/abs/math/9906097). The conditional-sum argument was inspired by the proof of [Bronder, Theorem 7.2(ii)](https://github.com/Aargau/katz-tao-four-slope/blob/4cb5d50889de47de3f33831e2bb0244fd4174577/paper/katz_tao_four_slope.tex). The random-table reduction can also be found in [Iqbal's three-slope proof](https://github.com/abdulrahimiqbal/verified-world-records/blob/00d4e4acac99c86358b61959a5b7b0019b10a453/examples/c3b_katz_tao/PROOF.md).

## Edits for this page

* The mathematics is written for GitHub.
* Comparisons with earlier unpublished versions of this proof are removed from the theorem statement and the paragraph after it.
* The last section is rewritten for this folder. It replaces links to working files that are not published here; the sources in its second paragraph are those listed in the original notes.
