# Part II. Reusing the sample inequality inside itself

[Overview](../PROOF.md) · [Part I](part-1.md) · [Part III](part-3.md)

## 1. Result and credit

With the exact time set and directions of [Part I](part-1.md), §1, the argument below gives
```math
\mathrm{SD}(R;-1)\le
\frac{22921906664994790213414884493505}{13706270917559698560395302587909}
=1.672366379073139486419371\ldots\lt 1.67236638.
```
This replaces rule (D) for the two sample calls. Sections 2–3 and 5–11 of Part I give the rest of the argument. We also use the proof of the linear binning assertion in §4(b) of Part I. No extra directions are needed. All notation for samples below is local.

The corner is due to Katz and Tao. The conditional approach draws on Davis and collaborators. The entire different-position construction, the terminal use of row 0, the two simultaneous linear maps and the recursive choice of multipliers are **Yu Masumoto's**, [follow-up manuscript, §§6.1–6.3](https://github.com/masmt555/arithmetic-kakeya-bound/blob/932795211dbb03efa0db9c02c7b8d4563406daaf/finite-directions-167244209/PAPER.md). This part uses a signed estimate, a different schedule of sample sizes and a direct substitution into the shifted pair. It relies on no numerical assertion from the follow-up.

## 2. A signed sample inequality

Use the last ordinary row 0 from §3 of Part I. Its untransformed entries are $B,C_0$. Write
```math
\delta=1/(B-C_0),\quad A=(B+1)\delta,\quad
T_k=\binom k2,\quad K_n=n-2+A,\qquad L_n=T_n+nA-\delta .
```
For finite real variables $Q,Y$ with any common finite condition let
```math
x=I(Q;Y),\quad y=H(Y),\quad u=H(Y\mid Q)=y-x,\quad
e(R)=\max_{0\ne t\in\mathcal{Q}(R)} I(Q;Y+tQ).
```
For $2\le n\le512$, with $W=2^{2^{140}}$ and $R_1=2048W$, we will show
```math
K_n x\le y-H(Q)+L_ne(R_1).\qquad\text{(N1)}
```
In this range $\delta\in(0,1)$, $K_n\gt 1$, $L_n\ge2K_n$ and $L_n\gt K_n+1$. The last three follow from $2.48\lt A\lt 2.49,\ 0\lt \delta\lt 0.05$ by taking the differences of successive terms or checking at $n=2$. The numerical inputs for those intervals are checked from the seed.

### First assume that Y determines Q

In this case $H(Q)=x$. Let $Y_i$ for $1\le i\le n$ be conditionally independent given $Q$ and the original common condition, each with the specified conditional law. Each $Y_i$ still determines $Q$. Set $a_1=0,a_n=1,a_i=i$ for $1\lt i\lt n$. Define
```math
U_i=\beta_i Y_i+a_iQ,\quad
F_k=(U_i-U_1)_{2\le i\le k},\quad
h_k=H(Y_1\mid F_k),\quad I_k=I(Q;F_k).
```
The multipliers are nonzero rationals with $\beta_1=1$. For (N1) they are all one. For the later improvement we use $n\le16$, $\mathrm{ht}(\beta_i)\le R_1$ and $e=e(R_2)$ with $R_2=64 R_1^3$. For the present calculation take $e=e(R_1)$. Full ranges for both cases are in §5 below.

Knowing $Y_1,F_k$ determines the first $k$ samples and $Q$, so $h_k=x+ku-H(F_k)$. In particular $h_1=y$. For any $b$ with $(a_i+b)/\beta_i$ nonzero and of allowed height for $i\le k$,
```math
H(Y_1+bQ\mid F_k)\le h_k-x+ke=:m_k.\qquad\text{(N2)}
```
Indeed, adjoining $F_k$ is equivalent to taking all $\beta_iY_i+(a_i+b)Q$. Their individual costs are at most $u+e$, and their joint conditional entropy given $Q$ is $ku$.

For $1\le k\lt n$ form in this order
```math
V=Y_1-a_{k+1}Q,\quad
r_k=k(u+e)-H(V,F_k),\quad
Z=\beta_{k+1}Y_{k+1}-V,\quad
J_k=I(V;Z\mid F_k),\quad s_k=r_k+J_k .
```
Then $F_{k+1}=(F_k,Z)$ and $r_k\ge0$ by (N2). From $V,Z$ recover $Y_{k+1}$, hence $Q,Y_1$. Conversely $Y_1$ determines $V$. Thus $H(V\mid F_k,Z)=h_{k+1}$ and $H(V\mid F_k)=m_k-r_k$. With $S_k=\sum_{i=1}^k s_i$ and $S_0=0$ we have
```math
h_{k+1}=h_k-x+ke-s_k,\qquad
h_k=y-(k-1)x+T_ke-S_{k-1}.\qquad\text{(N3)}
```

### Terminal comparison

At $k=n-1$ we have $V=Y_1-Q$. Under $F_{n-1}$ the outer graph is $(V,Y_1)$. With $Z$ also given, the inner graph is $(Q,V)$, since $V,Z$ determine $Q$. The cost of the new outer draw from its readout $V$ is exactly $I(V;Z\mid F_{n-1})=J_{n-1}$ by the copy rule of Part I. In particular its direction entropy under the enlarged condition is $h_{n-1}-J_{n-1}$. Its point cap is $m_{n-1}$ by (N2), since
```math
V+tY_1=(1+t)(Y_1-Q/(1+t)).
```
The inner graph has entropy $h_n$ and cap $m_n$, since
```math
Q+tV=t(Y_1+(1/t-1)Q).
```
Thus the upper-bound form of row 0 in (5) gives
```math
x-(n-1)e-J_{n-1}\le B(h_n-x+ne)-C_0h_n.
```
Insert (N3), divide by $B-C_0\gt 0$ and use $J_{n-1}\le s_{n-1}$. This gives
```math
u+L_ne-K_nx\ge S_{n-2}+r_{n-1}+(1-\delta)J_{n-1}
\ge S_{n-2}+(1-\delta)s_{n-1}.\qquad\text{(N4)}
```
Discarding the right side proves (N1) for graphs.

## 3. Passing to arbitrary pairs

Suppose a fixed finite collection of nonzero rational coefficients with at least two elements gives $Kx\le u+Le$ on graphs with arbitrary common conditions. Here $K\ge1$ and $L\ge 2K$. We prove $Kx\le y-H(Q)+Le$ on arbitrary pairs, using the same collection.

First, if $H(Q)\gt y$, two distinct translates recover both $Q,Y$, so $2(u+e)\ge H(Q)+u$. This is $2e\ge x+H(Q)-y$. Multiplying by $K\ge1$ proves the signed estimate even in this case.

Now $H(Q)\le y$. Write $a=H(Q\mid Y)\le u$. If $a=0$ there is nothing to prove. Otherwise take $l$ independent copies including their common conditions and a simultaneous linear map $\Phi$ as in §4(b) of Part I, applied to both aggregates. Work over an auxiliary prime field large enough for a linear encoding injective on the required finite supports and invertible slope denominators. In all entropy expressions we retain the original variables. Given $0\lt 2\epsilon\lt a$, put $b=\lfloor l(a-2\epsilon)/\log p_0\rfloor\log p_0$, the output capacity of the map in nats. The collision argument there gives one matrix for which, writing $C=(\Phi Q^l,\Phi Y^l)$,
```math
H(C\mid Y^l)\ge b-o(l),\qquad H(C\mid Q^l)\ge b-o(l).
```
Indeed the two expected nonnegative deficits both tend to zero after division by $l$, so their sum does too. As each individual output has entropy at most $b$ and conditioning on the other output gives at least $b-o(l)$, we have $2b-o(l)\le H(C)\le2b$. Hence the information lost on adding $C$ to the conditions is $b+o(l)$ for each variable and $2b+o(l)$ for the pair. Every nonzero translate loses at least $b-o(l)$, since $C$ supplies its map image and that image has at least this much entropy even given $Q^l$. No field version of the sum-difference conjecture has been assumed.

Normalize by $l$, then take $l\to\infty$ and $\epsilon\downarrow0$. Before the last limit, with primes denoting the quantities under the added condition, the estimates are
```math
x'=x+o(1),\quad u'=u-a+2\epsilon+o(1),\quad
H'(Q\mid Y)=2\epsilon+o(1),\quad e'\le e+o(1).
```
Here $u-a=y-H(Q)$. To apply the graph estimate before taking the limits, use the independent table in §2 of Part I to generate $Q^l$ from $Y^l$ and the conditions. Adding this table preserves the entropy of $Y^l$. In the normalized quantities $x'$ can only increase, by at most $H'(Q\mid Y)$, since its new value is a conditional entropy of $Q^l$ bounded above by the old marginal entropy of $Q^l$. Thus $u'$ can decrease by at most the same quantity and $e'$ can increase by at most that quantity. Encode the real vectors by a single real linear functional injective on all the finite supports in question. Applying the graph estimate and taking the limits proves the assertion. This proves (N1) also for arbitrary conditional pairs, as needed inside the next calculation.

## 4. Choosing a multiplier using a fresh sample

Return to a graph with $Q=Q(Y)$, and take $n=16$ or $n=6$ and $e=e(R_2)$. We will bound the positive terms in (N4). At step $k\lt n$, the list $F_k$ and the variable $V$ are fixed before selecting $\beta_{k+1}$. In particular $F_k$ does not involve the new sample.

For $k\gt 1$ take $j=n+1-k$ and $(P,L')=(K_j,L_j)$. Use (N1) under $F_k$ on $(\lambda Q,Y_1)$, with $\lambda=nR_1+1$. The mutual information is $x-I_k$ because $Y_1$ determines $Q$. For $t$ in the basic nonzero list, $\lambda t+a_i$ never vanishes. By (N2),
```math
I(Q;Y_1+\lambda tQ\mid F_k)
=I(Q;Y_1+\lambda tQ,F_k)-I_k\le ke-I_k .
```
For the inequality, conditional on $Q$ the tuple with $F_k$ has entropy $ku$ and unconditionally it has entropy at most $k(u+e)$. Therefore
```math
P(x-I_k)\le h_k-x+I_k+L'(ke-I_k),
```
or, using (N3),
```math
I_k\le \frac{u-(k-1+P)x+(T_k+kL')e-S_{k-1}}{L'-P-1}
=:D_k(S_{k-1}).\qquad\text{(N5)}
```
For $k=1$ take $D_1=I_1=0$.

Now use **the arbitrary-pair version** of (N1), under $F_k$, on $(V,Y_{k+1})$ with sample count $N=N_k$ from the table below. Its internal samples are drawn from that conditional law, separately from the samples defining $F_k$. Set $(K,L)=(K_N,L_N)$ for this calculation. Select a maximizing nonzero $t$ and set $\beta_{k+1}=-1/t$. Then $\beta_{k+1}(Y_{k+1}+tV)=Z$, so the resulting mutual information is exactly $J_k$. The choice is fixed for the joint law, averaged over all conditioning variables. It does not modify any previous multiplier.

The fresh sample is independent of $(V,F_k)$ given $Q$ and determines $Q$. Thus
```math
\begin{split}
I(V;Y_{k+1}\mid F_k)&=I(V;Q\mid F_k)=ke-r_k-I_k,\\ H(Y_{k+1}\mid F_k)-H(V\mid F_k)
&=y-I_k-(h_k-x+ke-r_k)\\ &=kx-T_{k+1}e+S_{k-1}-I_k+r_k .
\end{split}
```
Inserting these quantities in (N1) and adding $Lr_k$ to the lower bound for $LJ_k$ gives
```math
Ls_k\ge (kK+T_{k+1})e-kx-S_{k-1}-(K-1)I_k+(L-K-1)r_k.
```
Since $K\gt 1$ and $L\gt K+1$, a valid lower bound is
```math
s_k\ge f_k(S_{k-1})
=\frac{(kK+T_{k+1})e-kx-S_{k-1}-(K-1)D_k(S_{k-1})}{L}.\qquad\text{(N6)}
```

For the weights $w_k=1$ except $w_{n-1}=1-\delta$, the maps $s\mapsto s+w_k f_k(s)$ are increasing. Their slopes are $1-w_k/L$ at $k=1$, and $1+(w_k/L)((K-1)/(L'-P-1)-1)$ at later steps. Start $G_0=0$ and set $G_k=G_{k-1}+w_k f_k(G_{k-1})$. Equations (N4)–(N6) imply
```math
u+L_ne-K_nx\ge S_{n-2}+w_{n-1}s_{n-1}\ge G_{n-1} .
```
Write $G_{n-1}=g_x x+g_u u+g_e e$. With $1-g_u\gt 0$, set
```math
K^*=\left\lfloor \frac{K_n+g_x}{1-g_u}\right\rfloor_{30},\qquad
L^*=\frac{1+\left\lfloor 10^{30}(L_n-g_e)/(1-g_u)\right\rfloor}{10^{30}} .
```
The first operation rounds down to the $10^{-30}$ lattice. These operations only weaken the resulting estimate because $x,e\ge0$. Since $K^{\ast}\gt 1,L^{\ast}\ge2K^{\ast}$ we may apply §3 again. We have proved for **any pair**
```math
K^* x\le y-H(Q)+L^* e(R_2).\qquad\text{(N7)}
```
In particular the chosen $e$ in §5 of Part I may use the three coefficients $(K^{\ast},1,1)/L^{\ast}$ in (D). The signs of the entropy difference were retained.

## 5. Ranges, choices and numerical checks

The 44th ordinary estimate with 512 exceptions uses at most $Q_{44}(512)\le W$ by the recurrence of §3 in Part I. In (N4) for the outer graph omit $t=-1$ and the roots of $a_i-1/(1+t)$ for $i\lt n$. In the inner graph omit $t=0$ and the roots of $a_i+1/t-1$ for $i\le n$. Since $a_n=1$, there are at most $n$ omissions on either list. With $\mathrm{ht}(t)\le W$, the new coefficients before division by $\beta_i$ have height at most $(2n+1)W$. Thus the basic calculation with $\beta_i=1$ fits $R_1$. The initial differences $a_i-a_{k+1}$ also fit that bound and are nonzero.

For the second calculation $\mathrm{ht}(\beta_i)\le R_1$ and $n\le16$. The previous heights multiplied by $R_1$ fit $R_2$. In (N5), $|\lambda t|\ge\lambda/R_1\gt n$ and
```math
\mathrm{ht}\big((a_i+\lambda t)/\beta_i\big)
\le (n+\lambda)R_1^2\le(2n+1)R_1^3\le R_2.
```
All the secondary calls themselves use the basic lemma, with no deeper recursion. Finally $R_2\le 2^{2^{160}}$. Thus both sample multipliers in Part I still lie in its prescribed sets. Their heights only use the original seed, independently of any new round. Part I continues to use its current $p$ in (H).

Exact arithmetic gives the following values. The last two columns contain integers in units of $10^{-30}$.

| $n$ | $N_k$ in order | $10^{30} K^{\ast}$ | $10^{30} L^{\ast}$ |
|---:|---|---:|---:|
|16|35,64,92,118,141,163,183,200,216,230,241,251,258,264,268|16479106535526439619521718383997|159495632211098554202618600291749|
|6|15,25,34,40,44|6461196433484479883984100698885|29503512834469135860708521657871|

Substituting (N7) into (E) and (H) and running the 12 steps of Part I, §§5–8 with exact arithmetic, including all signs in (I), the required savings and every rounding, gives the ratio in §1.
