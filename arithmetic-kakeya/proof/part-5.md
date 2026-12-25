# Part V. Keeping the same marked time through successive corners

[Overview](../PROOF.md) · [Part IV](part-4.md) · [Part VI](part-6.md)

## 1. What this part adds

This part compares two sums using exactly the same noise. They recover the entire corner together. One of them also transmits the previous cheap point on the first line at the same discount in the new caps, so the point can be kept through the next corner. The inputs are [Part I](part-1.md), the signed sample argument of [Part II](part-2.md) with its step 12, [Part III](part-3.md), §§2–4 and the general instructions of [Part IV](part-4.md), §§2–5.

The ingredients are the corner of **Katz and Tao**, the approach through conditionally sampled lines used by **Cinna Davis and collaborators**, and **Yu Masumoto**'s finite induction, fourth line, redraw through a single value and sample comparison.

## 2. A comparison with one marked time

All entropies may be conditional on any common finite random variable. As before a choice made from the averaged entropies is fixed for that whole law. Write $(A,D)$ for a graph in which D determines A, $P_t=A+tD$, and use
```math
h=H(D),\quad H(P_t)\le m,\quad H(P_0)\le b,\quad 0\le b\le m,\quad d=m-b .
```
Time zero is the mark. Its separate bound is available even if it is omitted from the other point bounds. An instruction of type **D** with entries $(a,f)$ asserts
```math
m\ \ge\ a h+f d.\qquad\text{(R2)}
```
The ranges are in §5. We have $0\lt a\lt 1$, $0\le f\lt 1$. The initial comparison **oldD** uses $(p,0)$ from the step 12 scalar estimate.

Suppose **Z** with entries $(z_1,z_2,z_b)$ is valid. In this section abbreviate
```math
U=z_1m-z_2h-z_b d.\qquad\text{(R3)}
```
Use that instruction, equation (S1) of Part IV, only with $\rho=0$. Choose any available $w\ne0$ in the permitted range. Write $x=H(P_w)$ and $b_0=H(P_0)$. Draw a line 2 from the graph. Conditional on it draw lines 1 and 3 independently. Line 1 is drawn from the original kernel through $P_{w2}$, and line 3 from the original kernel through $P_{02}$. The kernels use the common condition. Each line has its original marginal. Put $W=P_{w1}=P_{w2}$.

The entropy of the three lines is exactly
```math
J=h+(h-x)+(h-b_0)=3h-x-b_0.\qquad\text{(R4)}
```
This follows because the graph direction determines every point, and the two additional draws are independent **given line 2**. We use no independence of the three directions. For any required nonzero $\lambda$ put
```math
Z_\lambda=W+\lambda D_3,\qquad Z=Z_1,\qquad z=H(Z).
```
The pair of lines 2 and 3 has just the law of (S1) with common time 0, even with line 1 present. Thus $H(Z_\lambda)\le U$, including $z\le U$. The same pair is used at different multipliers. No sum of these separate entropies is attributed to their joint law.

For any $c\ne w,0$ consider
```math
L=P_{c1}+D_3=Z+(c-w)D_1,\qquad y=H(L).\qquad\text{(R5)}
```
The two sums give $D_1=(L-Z)/(c-w)$. From line 1 obtain W, hence $D_3=Z-W$. Line 3 supplies $P_{03}=P_{02}$. The points at w and 0 now determine line 2. Consequently
```math
H(D_1,Z)=H(D_1,L)=H(Z,L)=J,\quad
H(D_1\mid L)=J-y,\quad I(D_1;Z)=h+z-J.\qquad\text{(R6)}
```
In particular $y\ge J-z$. The usual bound from a single endpoint can be weaker when the second meeting is prescribed.

For a small example let w equal one. Take the four equally likely pairs $(P_0,P_1)$ from $\lbrace0,1\rbrace\times\lbrace0,3\rbrace$. Their four differences are distinct, so each direction recovers its line. Each meeting costs one bit and (R4) gives four bits from the three lines. At $c=2$ choose the three pairs in order $(1,3),(0,3),(0,0)$. Then $D_1=2$, $D_3=0$, $Z=3$ and $L=5$. Subtracting gives 2 and recovers all three pairs. More generally the joint cost can be lower than that of two independent directions. On the two equally likely pairs $(0,0),(1,2)$ both meeting values recover everything and all three samples coincide. The joint cost in (R4) is one bit.

## 3. Choosing c and recovering the discount

Choose the constants $(K,F)$ of (N1), or (N7) when the selected count is 6 or 16. Thus $K\gt 1,\ F\gt K+1$. Use the signed sample inequality on the arbitrary pair $(Z,T D_1)$ where T is a fixed nonzero scale. It gives a nonzero $\eta$ such that
```math
I(Z;TD_1+\eta Z)\ \ge\ \frac{K(h+z-J)-h+z}{F}.
```
This is a new application with its own conditional law and its own internal samples. The factor T does not change $H(D_1)$ or its mutual information with Z. Set $c=w+T/\eta$, avoiding zero by §5. The left side is $I(Z;L)=y+z-J$ by (R5)–(R6). Thus
```math
y\ \ge\ J-z+\frac{K(h+z-J)-h+z}{F}.\qquad\text{(R7)}
```
One may omit the fraction throughout if just using $y\ge J-z$. The certificate of Part VII uses the fraction at every such step.

Consider the **original first line** given L. For every $t\notin\lbrace w,c\rbrace$ use the identity
```math
L=\frac{c-w}{t-w}P_{t1}+
\frac{t-c}{t-w}Z_{(t-w)/(t-c)}.\qquad\text{(R8)}
```
Each pair $(P_{t1},L)$ therefore costs at most $H(P_t)+U$. This uses the original marginal of line 1 and the original pair law of lines 2 and 3. They can be dependent. Subtracting y gives the new ordinary cap $m+U-y$. At **the same time zero**, the coefficient in the second term is defined and nonzero. We get $b+U-y$ there. Both are nonnegative since they are upper bounds for actual entropies, and the gap of the upper bounds is still d. No claim is made that the actual entropy dropped the same amount at different times.

Under L the old direction still determines its own intercept. Apply (R2) with the new caps and (R6). This gives
```math
m+U\ \ge\ aJ+(1-a)y+f d .\qquad\text{(R9)}
```
After (R7) the coefficient of J on the right is $1-(1-a)K/F\gt 0$, and the coefficient of z is $-(1-a)(1-(K+1)/F)\lt 0$. Hence replace $J$ by $J_0=3h-2m+d$ and z by U. With
```math
y_0=J_0-U+\frac{K(h+U-J_0)-h+U}{F}
```
we have proved
```math
m+U-y_0\ \ge\ a(J_0-y_0)+f d.\qquad\text{(R10)}
```
This is the instruction **cross**, with input types D, Z and the sample count. Expand (R10) using (R3) and solve for m. The two output coefficients in (R2) are rounded down. The proof uses an inequality with positive coefficient on J even when the fraction in (R7) is negative.

For orientation, dropping the fraction gives the elementary update
```math
a'=\frac{3+(2-a)z_2}{3+(2-a)z_1},
\qquad f'=\frac{1+f+(2-a)z_b}{3+(2-a)z_1}.
```
The coefficient $1+f$ shows how the earlier use of the mark contributes again. Dropping the new cap at zero would replace this by 1.

## 4. Inserting a marked inequality into the schedule

Use the **p**, **L**, **J**, **V**, **A** and **Z** meanings of Part IV §2 and the generation rules in §3 there. The two instructions **shift** and **retain** now take inputs $(\mathbf A,p,\mathbf D,n)$ and $(\mathbf Z,\mathbf L,p,\mathbf D,n)$ respectively. Here bold letters denote earlier results of the indicated type.

Start from the normalized pair for (S1) with cap one and entropy h. In this section $Z,z$ denote the mixed observation for this pair and its entropy. With the allowed overlap deficit $\rho$ and point costs $x_b,x_w$, let
```math
u=2h-x_b-z,\quad m=2-\rho-z,\quad \sigma=h-x_w,\quad w_o=1-\sigma .
```
Under Z the new graph has direction $X=P_{w2}$ and cap m. Proceed exactly as in Part IV §4 to the shift, with $g=(a_0-1)m-d_0u$ from $\mathbf A=(a_0,d_0)$ or with (S3) using $\mathbf Z,\mathbf L$. In both cases the fourth line was drawn through the particular mark C. The joint law of X and the noise N has $I(X;N)=q=I(C;N)$, and
```math
H(N+\alpha C)\le u+g-6q
```
for the required nonzero multipliers. These quantities are conditional on Z and whatever earlier data were given. With $T_{\ast}=I(X;N+C)$ we have $0\le T_{\ast}\le g-5q$.

The outer direction Y is drawn anew given the readout X and the original common condition. It recovers X. It is independent of the additional observations and N given those inputs. Its entropy after Z is exactly $u+\sigma$ by (2) in Part I. Thus the signed sample estimate on $(N+C,Y)$ with count n gives, in the notation of (S4),
```math
e_0=\frac{(K_n+1)T_*-\sigma-q}{F_n},\qquad
T\ge p u-w_o+(1-p)(q-T_*+e_0).
```
Here T is the information on X from $N+C+r X$ at the selected nonzero r. In detail the bound is obtained by learning $Y+\eta(N+C)$, using the scalar estimate on the outer graph and setting $r=-1/(\eta s)$ as in (H) of Part I. The new marked graph is conditioned on $N+C+r X$ in addition to Z. The auxiliary sum involving Y is **not** given to it.

From (G) the new graph has direction entropy and upper caps
```math
H=u-T,\quad M=m+g-T,\quad B'=m-T+q .
```
For the bound at r, before giving the new observation the point $P'_r=C+rX$ has cap m. The information still to be lost about X from $N+P'_r$ when that point is known is $q-I(P'_r;N)\le q$. This proves the claimed separate cap at r without adding any independence hypothesis. In particular $0\le B'\le M$ since $g\ge5q$.

Now translate time by r so that this very point has time zero. With $(a,f)$ from $\mathbf D$, replace the last line of (S4) by
```math
M\ge aH+f(M-B').\qquad\text{(R11)}
```
Insert the preceding formulas. Keep $1-x_b$, $1-x_w$, $q$, $\rho$, $g-5q-T_{\ast}$ and the gap in the lower bound for T as nonnegative variables. Exact arithmetic verifies positive coefficients on them and z in $aH+f(M-B')-M$. As in (I)–(J) of Part I, solve for z to get (S1). Retain the savings on $1-x_b$ and $\rho$, reducing the latter coefficient to $5/2$. This gives the new **Z** result. The ordinary induction and the scalar output by the unmarked minimum are unchanged. Each use of a result may generate its own fresh copies under its new common condition.

## 5. Heights and permitted exceptions

Use the same values $P_d=2^{2^{256+10d}},\ J_d=2^{104-5d}$ as in Part IV §5, now through depth 16. The least allowance is $2^{24}$. The construction there at depth zero works unchanged. Allow at most $J_d$ exceptional times on each required list and use the point-zero convention of §2 here. The old instructions and the first part of the shift obey the height calculations in Part IV §5, which use only that the new height is the 1,024th power of the old one and that the previous allowance is at least 32 times the new allowance. It remains to check both new calls.

* **cross.** Write P for $P_{d-1}$, j for $J_d$. The input has height $P^{1024}$. Take an available integer w between 1 and $j+1\lt P$. Take $T=P^2$ in (R7). All sample multipliers used have height at most P by Part II §5. Thus $|T/\eta|\ge P$ and $c=w+T/\eta$ cannot be 0 or w. Its height is at most $2P^4$. The point at c is not used as an ordinary bound. For $t$ of height at most P outside $w,c$, the multiplier $(t-w)/(t-c)$ has height at most $8P^7\le P^9$. This includes $t=0$. All (S1) applications, including the multiplier 1, therefore use at most $P(P^9)^3\lt P^{1024}$. The mark at zero can be restored to the allowed list of that call using $b\le m$. The earlier **D** comparison on the conditional line at height P omits at most $j+2$ points, within $32j$, and has its separate bound at zero.
* **shift or retain.** By Part IV §5 the ordinary bound on the translated graph is available through height $P^{14}$ outside the stated preimages, zero and r, with the separate bound at r. A further recentering sends $t\mapsto r+t$ with $\mathrm{ht}(r)\le P^3$. For $\mathrm{ht}(t)\le P$ this costs at most $2P^4$, and omission of the preimages costs at most $2j+4$ exceptions. The new zero has its separately proved cap, so (R11) applies.

Each input persists when the required height increases or the allowance is reduced. In (S1) the assumption on the list of pair costs then includes the old list. All inequalities are homogeneous, and the zero-cap case follows from two distinct allowed times.
