# Part IV. Choosing separate inequalities for the two uses of a pair

[Overview](../PROOF.md) · [Part III](part-3.md) · [Part V](part-5.md)

## 1. What this part adds

This part states the inequalities of Parts I to III as **instructions** with their own coefficients, so that every application may use different valid coefficients, including two uses in the same step. The argument uses [Part I](part-1.md), the sample inequalities of [Part II](part-2.md) through step 12, and [Part III](part-3.md), §§2–4. No assertion here requires optimality of the order of the instructions.

Katz and Tao supplied the corner. The approach to conditional laws draws on Davis and collaborators. The finite iteration, outer redraw, three rows, fourth line and sample calculation are due to Yu Masumoto.

## 2. What each instruction proves

All laws may have a common finite condition. Use the graph notation $(A,D)$, $P_t=A+tD$, $h=H(D)$ of Part I. Each result is at some height $P$ with a separate exceptional list of at most $j_0$ times per graph. Let $K\ge2$ be any integer. The labels of instructions have the following meanings.

* **p** is the scalar assertion $p h\le m$ with point cap $m$ at height $P$.
* **L**, **J**, **V** denote respectively the three rows (5) with coefficients $(l,c),(j,i),(t,f,r)$. They assert that the cap of the inner graph is at least $lu-cw',ju-iw',tu-fw'-r\mu'$ in the respective settings of (5). Here $u$ is the inner direction entropy, $\mu'$ the auxiliary cap, and $w'=u-H(Y)+m_o$ for the outer graph $(X,Y)$ of cap $m_o$. A nonzero reading and $X$ recover $Y$, and $X$ is read from the inner direction. Thus $H(Y)-m_o\le H(X)\le u$, so $w'\ge0$ even for the last two rows.
* **A** is the observation of Part I, §3, property 2, and the simultaneous bound (C) of Part I, §5, using coefficients $(a,d)$. Require the original cap at $PK^6$ and give the output at height $K$, with the same exception rules. In particular we choose a single point $C=A+c_{\ast}D$ and one noise law with $q=I(D;N)$ giving
```math
H(N+\alpha C)\le h+(a-1)m-dh-6q,\qquad
0\ne\alpha\in\mathcal{Q}(2K^2).
```
* **Z** has three coefficients $(z_1,z_2,z_b)$. Assume the cap at $PK^3$, with allowed $w\ne b$ and $\lambda\ne0$, all of height at most $K$. With two lines independently drawn over their common $P_b$, and $x_b=H(P_b)$, the assertion is
```math
H(P_{w2}+\lambda D_3)\le
z_1m-z_2h-z_b(m-x_b)-\tfrac52\rho.\qquad\text{(S1)}
```
Here $\rho\ge0$ is any common saving for which $H(P_{t2},P_{g3})\le2m-\rho$ for **every** $g$ of height at most $P$ outside $b,b+\lambda$ with $g,t$ allowed. The time $t$ is solved by (3). When forming this list require $t$ within the input height as well. In the actual derivation only a smaller list of $g$ is used, on which every solved $t$ lies in range apart from the stated exceptional set. In particular a nontrivial saving cannot be asserted solely from a single pair. Taking $\rho=0$ gives (B).

All statements persist as $P$ increases and $j_0$ decreases. In particular (S1) then assumes the pair bounds on at least the previous list. The instructions with names starting in **old** are the corresponding results of step 12 of Part II. The retained L is the ordinary seed row, still valid at the larger height. For **oldZ** use (J) at step 12 with the recorded overlap multiplier, which exceeds $5/2$. Its proof needs only $g$ up to $P_{11}^{50}\le P_{12}$. The case of zero cap follows from two allowed readings, with $\rho=0$ forced by a nonempty pair list.

## 3. Generating new rows and observations

Given a **Z** and a **J**, write $\theta=1+2j-i$. The instruction **obs** returns
```math
a=1+\frac{\theta+z_1}{1-j},\qquad
d=1+\frac{3j-i+z_2}{1-j}.\qquad\text{(S2)}
```
Indeed, choose the unrestricted minimum in §2 of Part I. Use (S1) for every required multiplier in (3) and drop $z_b(m-x_b)$. The second half of (6) then gives
```math
y\le\frac{(\theta+z_1)m-(3j-i+z_2)h}{1-j}
-\frac{5/2-i}{1-j}\rho .
```
The checked coefficient of $\rho$ is at least 6. The fourth draw and the two measurement identities in §§3 and 8 of Part I give (C) and property 2. For **beta** the same argument with $l_1=1$ and $y\ge h-\ell,\ \ell\le\rho$ gives $p=(\theta+z_2)/(\theta+z_1)$.

For **renew0**, **renew1**, **renew2**, use the given **A** and separate inputs for (9) and the return in (10). Denote the direct row by $(\lambda,\gamma,r_0)$ with $r_0=0$ in the first two cases. At the direct observation its readout from the new direction is unchanged up to the transformations specified in §3 of Part I. Given the observation, redraw the outer direction through its readout alone. Equation (2) charges at most $T$ of lost entropy to that draw, with the auxiliary cap still available. Therefore
```math
a\mu\ge du+\lambda u-\gamma w'-r_0\mu'+(1-\lambda)T .
```
In (10), draw the outer direction from its readout alone independently of the noise given that readout. Under $U$ its *next* use is a fresh draw, now from the readout of the noise. Its entropy drops by at most $\Delta=I(N_o;U)$. Exactly as in (11), we may insert the following lower bounds for $T$.

| Operation | Direct row | Further input rows in order | Lower bound |
|---|---|---|---|
| renew0 | L | L $(l,c)$ | $lu-(1+c)w'$ |
| renew1 | J | V $(t,f,r)$ | $tu-(1+f)w'-r\mu$ |
| renew2 | V | J $(j,i)$ then V $(t,f,r)$ | $ju-iw'-\mu'+(1-j)(tu-(1+f)w'-r\mu')$ |

Each line follows by the same joint entropy calculations in Part I §3. The last line uses the additional row J under $V_s$ and the auxiliary graph. The inequality leading to (10) uses the return row alone, so its coefficients need not be the same as those in the direct call. Solving for $\mu$ gives the new lower-price row. The divisor in the middle line is $a+(1-\lambda)r$ and in the others is $a$.

## 4. Two ways to generate Z

Normalize the cap of the input graph to 1. For a fixed $w,b,\lambda$ in (S1), give $Z=P_{w2}+\lambda D_3$, $z=H(Z)$. Use
```math
X=P_{w2},\quad u=2h-x_b-z,\quad m=2-\rho-z,\quad
\sigma=h-x_w,\quad w_o=1-\sigma.
```
The inner graph under $Z$ is $(-\lambda A_3,X)$. The first outer direction is drawn from the original kernel through $X$ with the original common condition, ignoring $Z$. Under $Z$ its entropy is $u+\sigma$ by (2). There are two ways to obtain the noise and mark (C5) on this inner graph.

1. **shift** uses its first input **A**. Set $g=(a-1)m-du$.
2. **retain** uses its first two inputs **Z**, **L**. Use
```math
g=\frac{(1+2l+z_1)m-(1+2l+z_2)u+c w_o}{1-l}.\qquad\text{(S3)}
```
Indeed the proof of (C4) uses only (C1), a second unrestricted minimum and (S1) at that minimum. The new observation $L$ in Part III reduces direction entropy by $I(D_1;L)$ on the first inner line. To use the original outer graph, redraw independently given $D_1$ and the old condition. Its entropy drops by exactly the same amount, by (C2). The multiplier of the second deficit is at least $(5/2)/(1-l)\ge6$. Thus (C5) holds here too.

For both instructions the remaining inputs in order are **p**, another **Z**, and integers $n,k$. Discard all auxiliary outer draws. Attach $N$ to $X$ through the kernel just obtained conditional on $Z$. The mark $C$ is determined by $X$ under $Z$. Draw $Y$ independently of $(Z,N,C)$ given $X$ and the original common condition. Since the fourth line was drawn independently given the mark, $I(X;N\mid Z)=q=I(C;N\mid Z)$. As in §7 of Part I, with conditional entropies under $Z$,
```math
Q_*=N+C,\quad T_*=I(X;Q_*),\quad H(Q_*)=u-q+T_*,\quad T_*\le g-5q .
```
In particular $g\ge5q$. Apply (N7) for 16 or 6 samples, (N1) for all other counts, to $(Q_{\ast},Y)$ using $n$. These are signed estimates for arbitrary joint laws. Denote the selected coefficients for $n,k$ by $(K_n,L_n),(K_k,L_k)$. In the following system let $b_1,b_2,b_b$ denote the **last Z input**, with its own pivot coefficient.
```math
\begin{split}
e_0&=((K_n+1)T_*-\sigma-q)/L_n,\\ T&\ge p u-w_o+(1-p)(q-T_*+e_0),\\ H&=u-T,\quad M=m+g-T,\quad B'=m-T+q,\quad I_0=M+B'-H,\\ H-I_0+(K_k I_0-H+M)/L_k&\le b_1M-b_2 H-b_b(M-B').\qquad\text{(S4)}
\end{split}
```
The first two lines use (H), including the exact cost of $Y+\eta Q_{\ast}$. The cap at the specific shifted point is (G). It is no larger than $M$. The last line is (E) with $\rho=0$ for the new pair. Both samples have $L\gt K+1$, so replacing individual point entropies by their upper bounds is valid. In particular no loss on a sum of dependent variables has been dropped.

Use (I) of Part I with $S=m+g$ and (S4). Use the four explicit nonnegative slacks $1-x_b,1-x_w,g-5q-T_{\ast}$ and the gap in the lower bound on $T$. After expansion $A_z\gt 0$ and the coefficients of these slacks and $q$ are positive. Keep the first slack as in (J), keep $\rho$ with $A_\rho/A_z\ge5/2$, and drop the other nonnegative terms. This proves (S1) with new coefficients $(-A_0,A_h,A_b)/A_z$.

Round each new coefficient to scale $10^{30}$, down by the floor rule, up by the floor plus one rule. Round the first entry up and all others down for A and Z. Reverse that convention for L, J and V. Round p down. These weaken the assertions by nonnegativity, including $w'\ge0$. Every direct or return coefficient multiplying direction entropy lies strictly between its positive second coefficient and one. The two savings used in (S2) and (S3) are at least six. In the certificate of Part VII the least $A_\rho/A_z$ starts $2.557801062409655$.

## 5. A single finite list

Use
```math
P_d=2^{2^{256+10d}},\qquad J_d=2^{104-5d},\qquad 0\le d\le13
```
in this part. A source at depth zero may use $J_0$ exceptions. To see this in the earlier proof, replace the starting exception allowance $2^{30}$ in Part I §9 by $2^{128}$. With the extra change of allowance before the seed (B), the base cost in bits is at most 174 and $180\cdot7^{44}\lt 2^{160}$, with room for the factors 2 and 3 there. The twelve steps divide the allowance by $4^{12}$. The sample calculation itself only ever needs the original 512 exceptions at its own height $W$. Increasing the allowance on the other graphs changes none of those inputs.

For each new instruction let $P$ be the height of the deepest input, let $j_0$ be the desired new allowance, and use $P^{1024}$ for output height. The inputs allow $32j_0$ exceptions. In particular $j_0\ge2^{39}$ and the lists have more than enough distinct integers. Smaller depth prerequisites can be used at these heights and allowances.

* **obs and beta.** Require the original cap at $P^{1024}K^6$ for the observation. Choose nonzero $w,b$ of height at most $P$, and nonzero $c_{\ast}$ up to $12P^4K^2$, omitting the original forbidden list, in the unrestricted minimum before choosing any multiplier. For $l_1$ of height at most $2K^2$ and $s$ up to $P$, the multiplier $\lambda=l_1(1+1/s)$ has height at most $4PK^2$ after excluding $0,-1$. Thus (S1) requires only $P(4PK^2)^3$. In its pair hypothesis $g$ ranges up to $P$, and (3) gives height at most $12P^4K^2$ for the solved $t$. Every required $(b;t,g)$ is eligible for the minimum. Treat zero as one more forbidden input to (S1), so that the eligibility includes the nonzero condition. The shift $c_{\ast}+(c_{\ast}-w)s$ has height at most $36P^6K^2$. Both $c_{\ast}+t'$ and $c_{\ast}t'$ for $t'$ up to $K$ cost at most $24P^4K^3$. These serve the direct and the outer point lists for (6) and the two measurements. The preimages on the $s$ list and $0,-1$ cost at most $j_0+3$ omissions. The measurement transformations only need the original forbidden preimages and $0,1$. For scalar output put $l_1=1$ and omit all factors of $K$ in this calculation.
* **renew0, renew1, renew2.** Use **A** with parameter $P^2$, requiring $P^{13}$, and the other rows up to height $P$. The reciprocals $-1/s$ and ratios $t/s$ are covered, excluding zero. The measurement point list needs at most $j_0+3$ omissions. Original auxiliary and outer caps under extra conditions require only the old lists. In particular in the row 2 return, zero is omitted when using $N+(t/s)D$. No choice on a fiber is needed.
* **shift and retain, original cut.** For given $w,b,\lambda$ of height at most $K$, let $U=P^{110}$ and take $g$ up to $U$. The solved $t$ costs at most $3K^3U$ and $w+s$ at most $2KP$ when $s$ is up to $P$. Thus $P^{1024}K^3$ suffices. The assumed pair caps in (S1) cover all required pairs. There are at most $2j_0+2$ exclusions on $g$ from the original list, its injective preimages, and $b,b+\lambda$. Under the original cut the graph of direction $X$ therefore has height $U$ with that many exclusions. The outer law uses $w+s$ with at most $j_0$ preimages of forbidden times.
* **Inner mark.** Set $K_0=P^{14}$. In **shift** use **A** with this parameter, requiring $PK_0^6=P^{85}\le U$. In **retain** repeat the unrestricted minimum described in the first item, inside the conditional graph, using **L** in place of **J**. The first inner direction is rescaled by $c_{\ast}-w$, with readout coefficient its reciprocal, allowed in row 0. The needed height $P(4PK_0^2)^3\le P^{91}$ and the translations $36P^6K_0^2,24P^4K_0^3$ are within $U$. The new minimum excludes zero in addition to the $2j_0+2$ exceptions. Its solved pairs and special times require at most $2(2j_0+3)+2$ exclusions. The translated lists $C+tX$ of height parameter $K_0$ have just the preimages of the original conditional graph exclusions.
* **Return and specified point.** The samples use multipliers of height at most $P^2$. For the scalar input choose $s$ up to $P$ with zero and both the forbidden outer list and the preimages of forbidden $r=-1/(\eta s)$ on the translated list excluded. This costs at most $3j_0+5$ omissions. Then $r$ costs at most $P^3$ and $1-r/t$ at most $2P^3 K_0\le2K_0^2$ for nonzero $t$ up to $K_0$. Exclude $0,r$ from this generic calculation and include $r$ with its own bound. Choose a different allowed ordinary point up to $P$ for (E). The last **Z** with parameter $P^3$ uses at most $P^{10}\le K_0$ at the specified pivot and $\rho=0$. Even the combined omissions in each call cost less than $32j_0$.

Thus every prerequisite is available at its use, including the two different minima on a **retain** branch. Both are chosen for the law averaged over the already imposed conditions. A valid inequality may be used on two different conditional laws by generating the required copies separately on each one.
