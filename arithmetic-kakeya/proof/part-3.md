# Part III. Redrawing the original outer line at the second cut

[Overview](../PROOF.md) · [Part II](part-2.md) · [Part IV](part-4.md)

## 1. What this part adds

This part extends the shifted-pair calculation of Part I by keeping the original outer law available to a second cut. It gives a new price for the observation, (C5), and shows how to insert it, (C6) and (C7). Part IV uses both in the instruction **retain**. The earlier inputs are those of step 12 of Part II, on the time set of Part I with $P=2^{2^{256}}$.

Katz and Tao introduced the corner. Davis and collaborators used conditional information and near equality. Yu Masumoto introduced the finite iteration, the redraw through a single value, the original three rows and the recursive sample calculation used here. The present step uses Masumoto's direction row in the second cut.

## 2. A direction readout

Use entropies averaged over a finite common condition $\mathcal F$. Write $D\to A$ for exact recovery given $\mathcal F$. In this section the inner graph is $(A,D)$, with $D\to A$, entropy $u=H(D)$ and point cap $m$. An outer law with $Y\to D$ and ordinary cap $m_o$ on $D+sY$ has
```math
\sigma=H(Y\mid D)=H(Y)-u,\qquad w_o=m_o-\sigma\ge0 .
```
Indeed a single such nonzero reading and $D$ recover $Y$. When sampling the outer law on a newly generated variable with the conditional law of $D$, always make the draw with its original kernel given $D,\mathcal F$ only.

A direction row $(l,c)$ means
```math
m\ge l u-c w_o.\qquad\text{(C1)}
```
This is row 0 of (5). In particular suppose new data give another direction $D_1$ with exactly the old law given $\mathcal F$, and an observation $L$ jointly with it. Generate $\widetilde Y$ from $D_1,\mathcal F$ alone, independently of everything else given these. Then
```math
H(\widetilde Y\mid L)=H(D_1\mid L)+\sigma .\qquad\text{(C2)}
```
This follows by the chain rule, recovery and conditional independence. Every original point cap $m_o$ still holds after conditioning on $L$, by conditioning the law we have just reproduced. Thus if $D_1$ determines a new inner graph under $L$, the same $w_o$ applies to (C1). The actual reduction in outer entropy is $I(D_1;L)$. There is no assumption of independence given $L$.

Use $(a,d,B,C_0,D_{\ast},E,F,G,R_0,z_1,z_2,z_b)$ at step 12. Use $p=d/(a-1)$ and $(j,i)=((1+E)/D_{\ast},1/D_{\ast})$. Starting with the retained seed row $(l,c)=((1+C_0)/B,1/B)$, renew the direction row one or more times. With scale $10^{30}$ round $l$ down and round $c$ to the next grid point strictly above its value after each update
```math
l_{\rm new}=\frac{d+l+(1-l)l}{a},
\qquad c_{\rm new}=\frac{c+(1-l)(1+c)}{a}.\qquad\text{(C3)}
```
Indeed apply Masumoto's unchanged row 0 calculation (9)–(11) with the step 12 observation. It gives $am\ge du+lu-cw_o+(1-l)T$ with $T\ge lu-(1+c)w_o$. Both calls use the row from before that update. This proves (C3), including the rounding by nonnegativity of $u,w_o$. In the second call the new readout is the noise of the direction law. The outer sample is drawn anew, as in (C2).

## 3. Price of the observation on the inner graph

Here $w_o$ is still the outer cost in (C1). The point indices used for the inner corner will be $w_1,b_1,c_1$. Put $P_t=A+tD$. Draw line 2 from the inner law, then lines 1 and 3 independently conditional on 2 using respectively only $P_{w_1,2}$ and $P_{b_1,2}$. Choose $(w_1;c_1,b_1)$ in advance by the unrestricted minimum in §2 of Part I. Write $\rho_1$ for its deficit and
```math
L=P_{c_1,1}+l_1 D_3,\quad y=H(L),\qquad
q=I(P_{c_1,1};D_3)\le\rho_1 .
```
The coefficient $l_1$ is arbitrary in the specified nonzero list. In particular it need not equal the row coefficient $l$.

The original direction on line 1 has entropy $u$. Its marginal given $\mathcal F$ is unchanged. The triple has entropy $3u-x_{w_1}-x_{b_1}$ by the two independent joins. Given $L$ and $D_1$, recover line 1, then $D_3$ and line 3, then the two observations on line 2. Thus line 1 under $L$ has direction entropy
```math
u_L=3u-x_{w_1}-x_{b_1}-y .
```
For each ordinary observation required on this line, (3) expresses $L$ using that reading and the corresponding two-line variable of lines 2 and 3. This gives a cap under $L$ of $m+z_{\max}-y$. Here $z_{\max}$ is bounded using (J) of step 12, retaining its overlap term with coefficient $\tau_{12}$ and dropping the saving on its fixed pivot. Rounding weakens only $z_1,z_2$. Therefore
```math
z_{\max}\le z_1m-z_2u-\tau_{12}\rho_1.
```
For this point in the argument we need the actual pair cap $2m-\rho_1$ for all the solved times of step 12. Part IV, §5 checks it for the times used there. An estimate for a single prescribed pivot without this overlap term would lose the required saving.

Now apply (C2) to $D_1,L$ with the original outer kernel. Using (C1) on line 1 conditioned on $L$ gives
```math
m+z_{\max}-y\ \ge\ l u_L-cw_o\ \ge\ l(3u-2m-y)-cw_o .
```
This is where the direction readout matters. It yields
```math
y\le u+g-\frac{\tau_{12}}{1-l}\rho_1,\qquad
g=\frac{(1+2l+z_1)m-(1+2l+z_2)u+c w_o}{1-l}.\qquad\text{(C4)}
```
The multiplier of $\rho_1$ is greater than 6.

As in Masumoto's observation, now draw a fourth inner line over $C=P_{c_1,1}$ alone. Its direction is again called $D$ and put $N=D_3$. The redraw is independent of the three older lines conditional on $C,\mathcal F$. It has the inner law and $D$ determines $C$. Hence $I(D;N)=I(C;N)=q$, while $H(N)=u$. Scaling $L$ by $1/l_1$ gives, for the same choice of the triple and the same law at all allowed multipliers,
```math
H(N+\alpha C)\le u+g-6q,\qquad \alpha=1/l_1.\qquad\text{(C5)}
```
Since $H(N\mid C)=u-q$, we have $g\ge5q$. We may generate this joint law on any existing copy of $D$ by using the resulting kernel of $N$ given $D,\mathcal F$. The auxiliary $\widetilde Y$ used in (C2) is discarded. It has no role in this kernel.

## 4. Inserting the price

Return to the original graph of ordinary cap one and entropy $h$. For a fixed first pair at $w,b$ and multiplier $\lambda$, let $Z,z,X$ be as in §7 of Part I. Suppose the corresponding pair costs in (3) are at most $2-\rho$. Under $Z$ the inner graph $(-\lambda A_3,X)$ and the original outer law have parameters
```math
u=2h-x_b-z,\qquad m=2-\rho-z,\qquad
\sigma=h-x_w,\qquad w_o=1-\sigma .
```
Indeed $X=P_{w2}$ has the original time-$`w`$ law *before* giving $Z$. Generate a fresh $Y$ from the original kernel through $X$ without giving $Z$ to that kernel. Then under $Z$ we have $H(Y)=u+\sigma$ and the ordinary cap of $X+sY$ is one. When applying §3 above, $\mathcal F$ now includes $Z$. Its $D_1$ is a new copy of $X$ with the correct law conditional on $Z$. For (C2) use this same outer kernel, ignoring both the first and second observations except for the value of its input. Thus the $\sigma$ used in (C4) is unchanged on average, including the new observation in the conditioning. All these entropy assertions are averaged. A pointwise assertion at each value of $Z$ would require different hypotheses.

Use (C5) in (F)–(H), replacing $S$ by $m+g$. To be explicit, attach $N$ by the kernel just described. Draw a new $Y$ from the original time-$`w`$ kernel independently of $(N,C,Z)$ given $X$ and the original common condition. This is a separate draw from the one proving (C4). For $Q_{\ast}=N+C$ and $T_{\ast}=I(X;Q_{\ast})$, conditional on $Z$ we have
```math
H(Q_*)=u-q+T_*,\quad T_*\le g-5q,\quad
H(Y)=u+\sigma,\quad I(Y;Q_*)=T_* .
```
The first equality uses $H(Q_{\ast}\mid X)=u-q$. The last uses $Y\to X$ and the conditional independence of $Y,Q_{\ast}$ given $X,Z$.

Use $(K,L)$ and $(J,A)$ for the step 12 sample constants of (N7), at 16 and 6 respectively. Select $\eta$ as in §7 of Part I for $U=Y+\eta Q_{\ast}$. Apply the scalar estimate at step 12 to $(X,Y)$ conditioned also on $U$, and choose the resulting $s$. Set $r=-1/(\eta s)$, $P'_t=C+tX$ and $T=I(X;N+P'_r)$ before giving $U$ and still under $Z$. By (H),
```math
e_0=(K T_*-(u+\sigma)+(u-q+T_*))/L,\qquad
T\ge p u-w_o+(1-p)(q-T_*+e_0).\qquad\text{(C6)}
```
The shifted graph under $N+P'_r$ has entropy $H=u-T$, generic cap $M=m+g-T$, and pivot cap $B'=m-T+q$. For generic $t$, use $(N+P'_r)-(r/t)P'_t=N+(1-r/t)C$ and (C5), costing at most $m+g-5q-T$. At $r$ the possible extra information given $P'_r$ is at most $q$. Thus $M-B'=g-q\ge0$. Use (E) with $I_0=M+B'-H$ to obtain
```math
H-I_0+(J I_0-H+M)/A
\le z_1M-z_2 H-z_b(M-B').\qquad\text{(C7)}
```
Neither calculation treats $N$ as independent of its parent.

Part IV solves this inequality for $z$, with general coefficients.
