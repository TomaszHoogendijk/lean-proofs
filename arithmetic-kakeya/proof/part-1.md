# Part I. Two copies at a selected point

[Overview](../PROOF.md) · [Part II](part-2.md)

## 1. Statement

Take $M_0=2^{2^{256}}$. Use the finite set of rational times
```math
\mathcal{Q}(H)=\lbrace a/q:\ |a|\le H,\ 1\le q\le H,\ a,q\in\mathbb Z,\ \gcd(a,q)=1\rbrace.
```
With $a/q\in\mathcal{Q}(M_0)$ let
```math
R=\lbrace1/(M_0+1+a/q)-1\rbrace, \qquad
\mathcal{X}=\lbrace((M_0+1)q+a,-M_0 q-a)\rbrace,
```
where both braces run over **all** the indicated times. In particular $-1\notin R$ and every direction in $\mathcal X$ has coordinate sum $q$.

For every pair $X_0,Y_0$ of finitely supported real random variables we obtain
```math
H(X_0-Y_0)\le\beta\max_{s\in R}H(X_0+sY_0),\qquad
\beta=\frac{192621364456481817136431748101}{115178904039022173459960220292}
=1.67236670693812500082\ldots\lt 1.672366707 .\qquad\text{(1)}
```
In particular $\mathrm{SD}(R;-1)\le\beta$ and $\mathrm{AK}(\beta)$ holds. A proof using only finite entropy inequalities gives $1.672398086$. Section 10 gives both exact calculations. Parts II to VII improve this bound to $1.6722837$.

**Attribution.** Katz and Tao introduced the corner. Davis and collaborators used near equality to pass to conditional laws and recover information on the original projections. The closed choice of times, fourth line through the selected endpoint, single-observation coupling and seed recursion are Yu Masumoto's. The multiple-sample device and its extension to general variables in §4 follow his [second paper, §§6–7](https://github.com/masmt555/arithmetic-kakeya-bound/blob/932795211dbb03efa0db9c02c7b8d4563406daaf/finite-directions-167244209/PAPER.md), with a direct proof below. In particular we need neither his final numerical claim nor the later stages of his recursion.

The change made here is to put the **selected point** $C$ into the noise *before* transferring to a fresh line. Every test of that line produces a different ordinary point $C+rX$ with a special upper bound on its own conditional entropy. We use exactly that point as the shared point of a new pair. It would be incorrect to give the special cost of $N+C$ to $N+C+rX$ for every $r$. The two-sample construction itself is Masumoto's. The placement at the shifted point and the resulting recursive bound are the steps added here.

**Reading guide.** The seed and coupling arguments are in §§2–3. The finite variant uses §4(a) only, and the stronger variant uses both parts of §4. Sections 5–8 prove one round, §9 fixes all the finite ranges, and §11 returns to integer directions. All entropy computations use the chain rule, conditioning, subadditivity and invariance under invertible changes on the support. We also prove a limiting inequality in §4(b).

## 2. Finite laws and the two cuts

Line coordinates and variables used in sums are real and have finite support. Any common finite condition is implicit. Entropy is first averaged over this condition. Choices made using entropy are constants for the joint law. They never depend on the sampled value of the condition. Write a line as $(A,D)$, with $P_t=A+tD$. A graph means that $D$ determines $A$ given the common condition. A statement bounding $H(D)$ from above by a positive multiple of a maximum of point entropies for graphs extends to arbitrary pairs. Given the condition, draw a table independently of $D$ whose entry at $d$ has the conditional law of $A$ given $D=d$. Use its entry at $D$ and add the table to the condition. The direction entropy is unchanged and no averaged point entropy increases.

A graph has cap $m$ at height $H$ with $j_0$ exceptions if $H(P_t)\le m$ for $t\in\mathcal{Q}(H)$ outside a fixed set of size at most $j_0$. We initially suppress the height bounds. Section 9 gives all ranges used below.

### Copy rule

For an outer graph $(X,Y)$ suppose some data $(X',Z)$ have $X'$ distributed as $X$, conditional on the common condition. Identify $X=X'$ and draw $Y$ from the outer law given $X$ alone, with fresh randomness. Then $Y$ is independent of the other data given $X$, and $X$ is determined by $Y$. Consequently
```math
H(Y\mid Z)=H(Y)-I(X;Z).\qquad\text{(2)}
```
All original point caps of the outer law still hold after adding $Z$ to the condition. The outer line must be redrawn through the indicated variable each time this rule is used.

### Corner identities

Use $h=H(D)$ and $x_t=H(P_t)$. Choose $w\ne b,c$, with $c=b$ allowed. Draw line 2. Given it, draw 1 using only $P_{w2}$ and 3 using only $P_{b2}$, independently. Thus $P_{w1}=P_{w2}$, $P_{b2}=P_{b3}$. Here $P_{tj}$ denotes time $t$ on line $j$. For any nonzero $l$, and $s\ne0,-1$, put
```math
L=P_{c1}+lD_3,\quad y=H(L),\qquad
r=c+(c-w)s,\quad \lambda=l(1+1/s),\quad
Z=P_{w2}+\lambda D_3,\quad z=H(Z).
```
For $g\notin\lbrace b,b+\lambda\rbrace$ solve for the other time
```math
t=\frac{w(g-b)-\lambda b}{g-b-\lambda}.
```
This is injective as a function of $g$ and $t\ne b,w$. Substitution gives
```math
Z=\frac{w-b}{t-b}P_{t2}+\frac{t-w}{t-b}P_{g3},
\qquad
L=\frac{c-w}{r-w}P_{r1}+\frac{r-c}{r-w}Z .\qquad\text{(3)}
```

The pair 2,3 costs $2h-x_b$ in entropy. Adding line 1 costs $h-x_w$. Given $Z,D_3$ recover 3 and both points at $b,w$ on 2. Given $L,D_1$ recover 1, then $D_3$, then 3 and 2. Also
$\ell=I(P_{c1};D_3)=I(P_{c1};P_{b2})$ since $D_3$ determines $P_{b2}$ and is independent of $P_{c1}$ given this point.

For an upper bound $2m-\rho$ on every required $H(P_{t2},P_{g3})$ and $z_{\max}$ the maximum over the required $s$, we obtain
```math
\begin{array}{lll}
H(D_3\mid Z)=2h-x_b-z, & H(P_{g3}\mid Z)\le 2m-\rho-z,
& H(P_{w2}\mid Z)=2h-x_b-z,\\ H(D_1\mid L)=3h-x_w-x_b-y, & H(P_{r1}\mid L)\le m+z_{\max}-y,
& I(P_{c1};L)=y-h+\ell .
\end{array}\qquad\text{(4)}
```
The last equality uses $H(L\mid P_{c1})=h-\ell$. Thus $y\ge h-\ell$. In a corner with unrestricted ordinary joins, choose $(w;c,b)$ minimizing $2m-H(P_{c1},P_{b2})$ over the finite family in §9 *before* choosing $l$. Denote this minimum by $\rho$. Then $\ell\le\rho$. Since every $(b;t,g)$ is also a candidate, the required pair cost in (4) holds. For a prescribed $b$ only the first line of (4) will be used, with $\rho=0$ unless a separate bound for its pairs is available.

## 3. Seed estimates used in the proof

Here is an explicit version of Masumoto's ordinary induction. It is included to isolate what is being assumed about the two preprints. Let
```math
Q_0(j_0)=j_0+4,\qquad
Q_{n+1}(j_0)=36 Q_n(2j_0+6)^7.
```
For a state $(a,d,B,C_0,D_{\ast},E,F,G,R_0)$ put $p=d/(a-1)$. Write
```math
L_0=(1+C_0)/B,\quad c_0=1/B,\quad
j=(1+E)/D_*,\quad i=1/D_*,\quad
t_2=(1+G)/F,\quad b_2=1/F,\quad f_2=R_0/F .
```
Here $j$ is a coefficient and $j_0$ counts exceptions. We use $p\gt 1/2$ only at the terminal seed.

At level $n$ we prove the following properties simultaneously.

1. With cap $m$ at height $Q_n(j_0)$, $pH(D)\le m$.
2. With cap $m$ at height $Q_n(j_0)K^3$ for an integer $K\ge2$ and a graph of entropy $h$, one can choose $N$ with the direction law and a common change of coordinates. Measure either $D$ or $A$, denoted by $X_{\ast}$. For all $0\ne\kappa\in\mathcal{Q}(K)$ put $V=N+\kappa X_{\ast}$, $T=I(D;V)$. The new graph under $V$ has entropy $h-T$ and cap $am-dh-T$ at height $K$ with $j_0+3$ exceptions. For measurement $D$ the coordinates are $(A+cD,D)$, and for $A$ they are $(A,cD)$, with the same $c$ for all multipliers. 
3. For an outer graph $(X,Y)$ with cap $m$ and an inner graph $(A,D)$ with cap $\mu$, let $H_0=H(Y)-m,\ u=H(D),\ w'=u-H_0$. The following three rows apply at height $Q_n(j_0)$, with separate exception sets. The variable read from the inner graph has the same law as $X$ before any further conditioning.
```math
\begin{array}{c|c|c}
\text{row}&\text{variable read from the inner graph}&\text{lower bound on }\mu\\ \hline
0&\alpha D+\xi & L_0u-c_0w'\\ 1&A & j u-iw'\\ 2&A' & t_2u-b_2w'-f_2\mu'
\end{array}\qquad\text{(5)}
```
Here $\alpha\ne0$ is fixed, $\xi$ is known from the common condition, and in row 2 the additional graph $(A',D)$ has cap $\mu'$. Equivalently a row with entries $(f,g,r)$ from $(B,C_0,0),(D_{\ast},E,0),(F,G,R_0)$ is $H_0\le f\mu-gu+r\mu'$. This last convention explains the outward rounding rule.

The initial state is $(5,1,4,1,4,1,4,1,0)$. Two distinct point values determine the direction, giving $h\le2m,\ u\le2\mu$. For the observation take a conditionally independent $N$ of the direction law and $c=1$. The points at $1+t$ and $t$ have the required caps with at most the original number of exceptions. Then $5m-h-T\ge m$. For the rows, a nonzero outer point together with $X$ determines $Y$, giving $H_0\le H(X)\le u\le4\mu-u$.

### Obtaining the scalar output and an observation

Apply row 0 with inner graph 3 under $Z$ and outer graph $(P_w,D)$. The readout $P_{w2}=Z-\lambda D_3$ costs $x_w-(2h-x_b-z)$ by (2). Apply row 1 with inner graph $(P_{c1},(c-w)D_1)$ under $L$ and outer graph $(P_c,(c-w)D)$. Its readout costs $y-h+\ell$. Inserting (4) gives
```math
\begin{split}
2m-\rho-z&\ge L_0(2h-x_b-z)-c_0(m+x_w-h),\\ m+z_{\max}-y&\ge (j-i)(3h-x_w-x_b-y)+i(2h-m-y-\ell).
\end{split}\qquad\text{(6)}
```
These are the two inequalities we reuse with other choices of joins.

Put $z_1=(2+L_0+2c_0)/(1-L_0)$, $z_2=(2L_0+c_0)/(1-L_0)$. Then
```math
z\le z_1m-z_2h-\rho/(1-L_0),\qquad
y\le \frac{(1+2j-i+z_1)m-(3j-i+z_2)h}{1-j}
-\frac{1/(1-L_0)-i}{1-j}\rho .\qquad\text{(7)}
```
Write the first term on the right in the second inequality as $\bar y$. Set $a^+m-d^+h=m+\bar y-h$ before outward rounding. Since the coefficient of $\rho$ is at least one, $h\le y+\ell\le\bar y$ gives the next scalar bound.

Draw a fresh line 0 given $P_{c1}$ alone and take $N=D_3$. Thus $I(D_0;N)=\ell$. For $V=N+\kappa X_{\ast}$ we have $H(V)=h-\ell+T$. When measuring $D_0$ take $v'=c+t,\ l=-t/\kappa$. When measuring $A_0$ take $v'=ct,\ l=(t-1)/(\kappa t)$. Then $V-L/l$ is respectively $\kappa P_{v'0}/t$ or $-\kappa P_{v'0}/(t-1)$. Exclude $0,1$ and the preimages of forbidden $v'$. Subtracting $H(V)$ from $H(V,P_{v'0})\le m+y$ proves the next observation bound. Neither the minimizing triple nor the fresh draw depends on the multiplier.

We shall use the following extra consequence of **the last** ordinary observation. At level 43 the coefficient of $\rho$ in (7) exceeds 6. At level 44, given cap $m$ and entropy $u$ on a graph $(A,X)$, let $C=A+cX$ be the selected ordinary point, $q=I(X;N)$, and $S=am-du$. Then
```math
H(N+\alpha C)\le u+S-m-6q\qquad
(0\ne\alpha\in\mathcal{Q}(2K^2)).\qquad\text{(8)}
```
Indeed, scale $L$ with $l=1/\alpha$. Its law is the required sum after scaling, and $q=\ell$. Also $S-m\ge5q$ since $y\ge u-q$. We will avoid the zero multiplier in (8).

### Updating all three rows

Let $(\lambda_0,\gamma_0,r_0)$ be a lower-price row in (5), so that $M_V=\lambda_0u-\gamma_0w'-r_0\mu'$. In the inner graph apply the observation with measurement $D,A,D$ for rows $0,1,2$ respectively. Choose the largest $T$ in the required finite list. Recreate the outer law using (2). The direction entropy drops by $T$ and the outer entropy by at most $T$. Since the coefficient of $H_0$ in the lower price is nonnegative, the new lower bound is at least $M_V-\lambda_0T$. This gives
```math
a\mu\ge du+M_V+(1-\lambda_0)T.\qquad\text{(9)}
```

For row 0 put $N_o=\alpha N+\xi$, otherwise $N_o=N$. For the original inner data generate the outer graph from its readout alone. Let $U=Y+N_o$, $\Delta=I(N_o;U)$, and let $J$ bound $I(X;N_o-X/s)$ for the required nonzero $s$. Because $X$ is determined by $Y$ and $Y$ is drawn from $X$ alone,
```math
H(U)=H(Y)+H(N_o\mid X)-u+\Delta .
```
The pair $(X+sY,U)$ is equivalent to $(X+sY,N_o-X/s)$. Consequently
```math
H(X+sY\mid U)\le w'+J-\Delta.\qquad\text{(10)}
```
Under $U$, $(-X,N_o)$ is a graph, since $U,N_o$ recover $Y$, and $-X+sN_o=sU-(X+sY)$. In row 0 read $N_o$ and reuse row 0. Otherwise reproduce the old $A(N)$ or $A'(N)$ from $N$ and use it in row 2. The auxiliary graph keeps its original cap before conditioning and hence also afterwards. Make a **new** outer draw through this readout. Its cost is at most $\Delta$. The inner entropy is $u-\Delta$, so that
```math
J\ge M_{\rm ret}-w'+(1-\lambda_{\rm ret})\Delta
\ge M_{\rm ret}-w' ,
```
where $M_{\rm ret}$ is evaluated at the original $u,w'$ and auxiliary cap $0,\mu,\mu'$ respectively.

Rows 0 and 1 allow $J=T$. For row 2 put $V_s=N-X/s,\ J_s=I(D;V_s)$, $X=A'$. Then $V_s+(X+tD)/s=N+(t/s)D$. Each translated variable has conditional entropy $H(N\mid D)$ given $D$, so $H(X+tD\mid V_s)\le\mu'+T-J_s$. Reapply row 1 to the auxiliary graph with an outer cost at most $J_s$. This gives $T\ge ju-iw'-\mu'+(1-j)J_s$. Since $J_s\ge I(X;V_s)$, we may use the maximum of the $J_s$ as $J$. Thus the lower bounds to insert for $T$ in (9) are
```math
\begin{array}{ll}
0&L_0u-(1+c_0)w',\\ 1&t_2u-(1+b_2)w'-f_2\mu,\\ 2&ju-iw'-\mu'+(1-j)\big(t_2u-(1+b_2)w'-f_2\mu'\big).
\end{array}\qquad\text{(11)}
```
Solving the three linear inequalities for $\mu$ defines the new rows. All row entries on the right use the old state. To see the readout in the conditioning step of row 2 explicitly, the measurement of $D$ changes only the ordinary intercept. The auxiliary pair $(A',D)$ is unchanged. For row 1, the rescaling of $D$ leaves the intercept $A$ unchanged, and for row 0 a change of intercept leaves $D$ unchanged.

To make the conversion explicit, write the resulting inequality as $A_r\mu\ge U_ru-V_rw'-W_r\mu'$ with
```math
\begin{array}{c|l|l}
r&A_r&U_r\\ \hline
0&a&d+L_0+(1-L_0)L_0\\ 1&a+(1-j)f_2&d+j+(1-j)t_2\\ 2&a&d+t_2+(1-t_2)(j+(1-j)t_2)
\end{array}
```
and
```math
\begin{array}{c|l|l}
r&V_r&W_r\\ \hline
0&c_0+(1-L_0)(1+c_0)&0\\ 1&i+(1-j)(1+b_2)&0\\ 2&b_2+(1-t_2)(i+(1-j)(1+b_2))&f_2+(1-t_2)(1+(1-j)f_2).
\end{array}
```
The new upper row is $(A_r/V_r,U_r/V_r-1,W_r/V_r)$ since $w'=u-H_0$.

We round the entries of the original state units with scale $10^{30}$. Round $a,B,D_{\ast},F,R_0$ by $(\lfloor10^{30}x\rfloor+1)/10^{30}$ and $d,C_0,E,G$ by $\lfloor10^{30}x\rfloor/10^{30}$ at every update. The changes weaken the upper bounds. Exact arithmetic verifies all 44 transitions, $0\lt c_0\lt L_0\lt 1$, $0\lt i\lt j\lt 1$, $0\lt b_2\lt t_2\lt 1$, $f_2\ge0$, and the required signs in (7). The last saving factor starts $6.4737650057$. The starting coefficients in §5 use state 44, with $p=0.59792783406\ldots$ and $v=1-p$.

## 4. Information retained by some translate

Here $P$ denotes the height of the current scalar estimate, with at least 42 exceptions allowed. Let $Q,Y$ be any two finite-support random variables and set $a_0=H(Q\mid Y)$, $x=I(Q;Y)$ and $y=H(Y)$. We seek a lower bound on
```math
e=\max_{0\ne t\in\mathcal{Q}(P^2)} I(Q;Y+tQ).
```
The following argument is a variant of Masumoto's use of samples with distinct positions. It works directly with arbitrary pairs.

### (a) A finite argument

For $2\le n\le41$ draw $Y_i$ independently given $Q$, each with the conditional law of $Y$. Put $U_i=Y_i+iQ$ and $`F_k=(U_i-U_1)_{2\le i\le k}`$. For $k\lt n$ write $V=Y_1+(1-(k+1))Q$. The pair $V,F_k$ is equivalent to the $k$ variables $Y_i+(i-k-1)Q$. Their joint entropy given $Q$ is $k(y-x)$, and each individual entropy is at most $y-x+e$. Thus $I(Q;V,F_k)\le ke$. The fresh $Y_{k+1}$ is independent of these variables given $Q$. Consequently
```math
\begin{split}
H(F_{k+1})-H(F_k)
&=H(Y_{k+1}-V\mid F_k)\\ &\ge H(Y_{k+1}\mid V,F_k)\ge y-ke,\\ H(F_n)&\ge (n-1)y-\binom n2 e.
\end{split}\qquad\text{(12)}
```
For the second inequality in (12), data processing gives $I(Y_{k+1};V,F_k)\le I(Q;V,F_k)$. Since $H(F_n)\le\sum_i H(U_i)\le n(y-x+e)$, this gives
```math
\boxed{n x\le y+\binom{n+1}{2}e}.\qquad\text{(13)}
```
No assumption that $Q$ is a function of $Y$ has been made.

### (b) Stronger estimate using the homogeneous entropy inequality

Any one of the established scalar estimates gives, on its own fixed input set, the following inequality for arbitrary $A,D$ with an arbitrary finite common condition,
```math
p H(D)+v H(A\mid D)\le\max_t H(A+tD).\qquad\text{(14)}
```
Here $v=1-p$. For completeness we give the limit argument used by Masumoto, who credits Pohoata and Zakharov.

Let $\omega=H(A\mid D)\gt 0$. If it is zero, use the scalar estimate directly. On the finite supports in question choose a rational-linear functional on the rational span of the values, with rational output, injective on the union of the supports of $A,D$ and the finitely many $A+tD$. Such a functional exists by avoiding finitely many proper hyperplanes. Clear denominators of the images of $A,D$. Choose a prime $p_0$ large enough to keep all needed values distinct modulo it and make all slope denominators invertible. Use their residues only to generate conditioning data.

Take $N$ independent copies including their common conditions. Write $D^N,A^N$ for the vectors and $\Phi$ for a matrix with $r=\lfloor N(\omega-2\delta)/\log p_0\rfloor$ rows, where $0\lt 2\delta\lt \omega$ and logarithms are natural. One can choose a deterministic matrix over the prime field with
```math
H(\Phi A^N\mid D^N)\ge r\log p_0-o(N).
```
Indeed, the event of a conditional atom of mass at most $\exp(-N(\omega-\delta))$ has probability tending to one by the law of large numbers for conditional information. Except on a set of conditioning values of mass $o(1)$, that event has conditional probability at least $1/2$. After restriction and normalization, each atom has mass at most $2\exp(-N(\omega-\delta))$. For a matrix with independent uniform entries the expected collision probability is at most $p_0^{-r}+2\exp(-N(\omega-\delta))$ since distinct vectors collide with probability $p_0^{-r}$. Shannon entropy dominates minus the logarithm of collision probability by convexity. Apply convexity again to average over the matrix. Conditioning on the event indicator can only lower entropy on average. This proves the claimed existence with one fixed matrix after averaging over the original conditions.

Add $(\Phi A^N,\Phi D^N)$ to the conditions. Direction entropy loses at most $r\log p_0+o(N)$ since this pair has entropy at most $2r\log p_0$ and conditional entropy given $D^N$ at least $r\log p_0-o(N)$. Each point loses at least $r\log p_0-o(N)$ since its image under the matrix is determined and has that much entropy even given $D^N$. Apply the scalar inequality to the original real vectors under the enlarged condition. To encode them as reals take a single real linear functional injective simultaneously on the finitely many vector supports, again avoiding a finite union of hyperplanes. Divide by $N$, take $N$ to infinity and then $\delta$ to zero. This yields (14). The times and their exceptions stayed fixed throughout.

Return to (12). For any $b\in\mathcal{Q}(P)$ avoiding $0,-1,\ldots,1-n$,
```math
H(Y_1+bQ\mid F_n)\le n(y-x+e)-H(F_n),
```
because adjoining $F_n$ gives exactly the tuple $Y_i+(b+i-1)Q$. All the nonzero coefficients have height at most $P^2$.
Put $J=H(Y_1,Q\mid F_n)=x+a_0+n(y-x)-H(F_n)$ and $\omega'=H(Q\mid Y_1,F_n)\le a_0$. Apply (14) with direction $Y_1$ and intercept $Q$. The inputs are proportional to $Y_1+bQ$ for $b$ the reciprocal of the tested time. Omit zero and the forbidden reciprocals. Hence
```math
pJ-(2p-1)\omega'\le n(y-x+e)-H(F_n).
```
Use $p\gt 1/2$, $\omega'\le a_0$ and (12) to obtain
```math
\boxed{K_n x\le y-H(Q)+L_n e},\qquad
K_n=n-2+1/v,\qquad L_n=\binom n2+n/v .\qquad\text{(15)}
```
This derivation uses the homogeneous scalar conclusion only. It also explains why no entropy of the noise can silently be removed from (13).

## 5. What one step assumes

Keep the conventions of §2. Point caps and entropy are averaged over every common condition. A direction selected using the distribution is fixed across all values of the random variables. Set
```math
P_\nu=2^{2^{160+8\nu}},\qquad J_\nu=2^{30-2\nu}\qquad(0\le \nu\le12).
```
At step $\nu$ use at most $J_\nu$ forbidden times per graph. Let $P=P_\nu$. All assertions below are for arbitrary such forbidden sets.

* At height $P$ keep the scalar estimate $pH(D)\le m$ with $p=d/(a-1)$ and rows 1 and 2 of (5). Row 0 is needed only to initialize the next item and build the seed. Always $1/2\lt p\lt 1$ and $v=1-p$.
* For every integer $K\ge2$ and cap $m$ at height $PK^3$, we have an upper bound for **two** copies drawn independently over their shared point at $b$. For any distinct ordinary $w,b$ of height at most $K$ and any $0\ne\lambda$ of that height,
```math
H(P_{w2}+\lambda D_3)\le z_1m-z_2 h-z_b(m-x_b),
\quad h=H(D),\quad x_b=H(P_b).\qquad\text{(B)}
```
* With cap $m$ at height $PK^3$ we have the observation of §3 with output height $K$. In particular there are a single selected $C=A+cD$ and one noise variable $N$ of the direction law such that, with $q=I(D;N)$ and $S=am-dh$,
```math
H(N+\alpha C)\le h+S-m-6q
\quad(0\ne\alpha\in\mathcal{Q}(2K^2)).\qquad\text{(C)}
```
The point $C$ and the ordinary inputs $C+tD,\ A+ctD$ of height parameter $K$ are taken from the original point list. $C$ is allowed, and for each map at most the original number of exceptions have to be omitted.

At level 0 use the 44th ordinary state in §3. Estimate (B) follows from the first line of (6), fixing $w,b,\lambda$ and taking $\rho=0$. No third sample is needed. The starting values are
```math
z_1=\frac{2+L_0+2c_0}{1-L_0},\quad
z_2=\frac{2L_0+c_0}{1-L_0},\quad z_b=\frac{L_0}{1-L_0}.
```
The simultaneous assertion (C) is (8).

For each of two sample counts we use a linear expression
```math
\mathcal E_n(x,y,q_0)=a_n x-b_n y+c_n q_0 .
```
Here $x=I(Q;Y)$, $y=H(Y)$ and $q_0=H(Q)$. For the given form some nonzero $\eta$ of height at most $P^2$ satisfies $I(Q;Y+\eta Q)\ge\mathcal E_n$. The choices used are
```math
\begin{array}{c|c}
\text{rule}&(a_n,b_n,c_n)\\\hline
n=0 &(0,0,0)\\ \text{finite, (13)} &(n,1,0)/\binom{n+1}{2}\\ \text{homogeneous, (15)} &(n-2+1/v,1,1)/(\binom n2+n/v).
\end{array}\qquad\text{(D)}
```
For zero samples take $\eta=1$. The argument in §4 is uniform for all the scalar estimates here. For the homogeneous rule, apply (14) with the current $p$ and its fixed time set each time.

## 6. Two copies over the selected point

On a graph with direction entropy $H$, ordinary cap $M$ and a specific time $b$ with cap $B'\le M$, choose an ordinary $w\ne b$. Denote the actual point entropies by $x_w,x_b$. Sample two lines 2 and 3 independently over $P_b$ and set $V=P_{w2}$. Then
```math
I(V;D_3)=I(P_w;P_b)=x_w+x_b-H .
```
The first equality uses conditional independence through the point recovered from $D_3$. The second uses recovery of the original line from its two distinct observations. Use (D) with $Q=V,\ Y=D_3$ and the **inner** sample count $k$. For the reciprocal multiplier $\lambda=1/\eta$,
```math
\begin{split}
H(V+\lambda D_3)
&=H-I(V;D_3)+I(V;D_3+\eta V)\\ &\ge H-(x_w+x_b-H)+\mathcal E_k(x_w+x_b-H,H,x_w).
\end{split}
```
As $a_k+c_k\lt 1$, this last expression is decreasing in each point entropy. Replacing $x_w,x_b$ by $M,B'$ gives a lower bound. On the other hand (B) holds for the **same** multiplier. With $I_0=M+B'-H$ we have proved
```math
\boxed{H-I_0+\mathcal E_k(I_0,H,M)
\le z_1 M-z_2H-z_b(M-B').}\qquad\text{(E)}
```
For zero samples the left side is simply $2H-M-B'$. Thus no approximation by a typical or an independent pair of points is needed.

## 7. The shift and its costs

In an outer graph of cap one and entropy $h$, fix ordinary $w\ne b$ and a nonzero $\lambda$. Write $x_w=H(P_w), x_b=H(P_b)$. Draw the two lines over $P_b$ and form
```math
Z=P_{w2}+\lambda D_3,\quad z=H(Z),\quad X=P_{w2}=Z-\lambda D_3 .
```
Assume that the pairs in (3) have joint entropy at most $2-\rho$ for the required $g$. Always $\rho=0$ is possible by subadditivity. The unrestricted corner used to generate the next observation supplies a possibly positive $\rho$.

Under $Z$, $(-\lambda A_3,X)$ is a graph with entropy and cap
```math
u=2h-x_b-z,\qquad m=2-\rho-z.
```
This follows exactly from (3)–(4) since $-\lambda A_3+gX=gZ-\lambda P_{g3}$. Its observation (C) supplies $C=-\lambda A_3+cX$ and $N$ with $H(N\mid Z)=u$. The noise can be attached to the original pair by its kernel given $X,Z$ and the common condition. No change to the original joint law is needed.

In the following equations all entropies are conditional on $Z$ as well as the original common condition, unless explicitly stated otherwise. Set $S=am-du$, $q=I(X;N)$, $Q_{\ast}=N+C$, $T_{\ast}=I(X;Q_{\ast})$. Then
```math
H(Q_*)=u-q+T_*,\qquad T_*\le S-m-5q.\qquad\text{(F)}
```
For a nonzero $r$ with $P'_r=C+rX$ ordinary before the next conditioning, let $Q_r=N+P'_r$, $T_r=I(X;Q_r)$. Then $H(Q_r)=u-q+T_r$. For nonzero $t\ne r$,
```math
Q_r-\frac rt P'_t=N+(1-r/t)C .
```
Thus the joint cost of $Q_r,P'_t$ is at most $m+u+S-m-6q$ for every allowed $t$, and $H(P'_t\mid Q_r)\le S-5q-T_r$. At the point $r$ itself the chain rule gives
```math
I(X;Q_r\mid P'_r)=I(X;N\mid P'_r)=q-I(P'_r;N)\le q,\qquad
H(P'_r\mid Q_r)\le m-T_r+q .
```
Consequently (E) can be used under $Z,Q_r$ with
```math
H=u-T_r,\qquad M=S-T_r,\qquad B'=m-T_r+q .\qquad\text{(G)}
```
By (F), $M-B'=S-m-q\ge0$. This point stays available even if it was omitted from the calculation for generic $t$.

Now attach the outer direction $Y$ from the original line law given $P_w=X$ **without** giving $Z$ to that kernel. It is drawn independently of $(Z,N,C)$ given $X$ and the original common condition. Before $Z$ is given, $X$ has the required point law. After $Z$ is given, $X$ is still determined by $Y$ and $Y$ is independent of $(C,N)$ given $X$. Set $\sigma=h-x_w$. Equation (2) gives
```math
y_0=H(Y\mid Z)=u+\sigma,\quad
I(Y;Q_*\mid Z)=T_*,\quad H(Q_*\mid Y,Z)=u-q .
```
Here $h,x_w$ are the original entropies before $Z$. Use the **outer** sample count $n$ in (D) with this pair and choose a multiplier $\eta$. For $U=Y+\eta Q_{\ast}$,
```math
\begin{split}
H(U\mid Z)&=y_0-T_*+e,\quad
e=I(Q_*;U\mid Z)\ge e_0=\mathcal E_n(T_*,y_0,u-q+T_*),\\ H(Y\mid Z,U)&=y_0+u-q-H(U\mid Z).
\end{split}
```
Apply the current scalar estimate under $Z,U$ to $(X,Y)$. For some allowed $s\ne0$, $B_s=X+sY$ has $H(B_s\mid Z,U)\ge pH(Y\mid Z,U)$. Let $r=-1/(\eta s)$ and use the exact relation $U-B_s/s=\eta Q_r$. Before conditioning on $U$ the cost of $B_s$ is at most one by its original law. Hence
```math
p(y_0+u-q-H(U\mid Z))\le 1+u-q+T_r-H(U\mid Z).
```
For this same $r$, writing $T=T_r$,
```math
\boxed{T\ge pu+\sigma-1+v(q-T_*+e_0).}\qquad\text{(H)}
```
Every price in (G) applies to that $T$. In particular (H) makes no assumption that the first two variables being added to form $U$ are independent.

## 8. Updating the estimates

Use the sample counts $(n,k)$ of §10. Each coefficient below is found with linear functions of eight indeterminates. In a graph of cap one take the nonnegative slacks
```math
d_b=1-x_b,\quad d_w=1-x_w,\quad
i_R=S-m-5q-T_*,\quad i_T=T-pu-\sigma+1-v(q-T_*+e_0).
```
Use (F)–(H) to substitute the variables of (G) in (E). Subtract its right side from its left. The result has the form
```math
A_0+A_h h+A_z z+A_b d_b+A_w d_w+A_\rho\rho
+A_q q +A_R i_R + A_T i_T\le0 .\qquad\text{(I)}
```
In all rounds $A_z,A_b,A_w,A_\rho,A_q,A_R,A_T$ are strictly positive. In particular removing $q$ is justified only after both (F) and (G) have been used. Thus the rational numbers
```math
(\widehat z_1,\widehat z_2,\widehat z_b,\tau)
=(-A_0,A_h,A_b,A_\rho)/A_z
```
give, undoing the unit normalization, for original cap $m_0$,
```math
z\le\widehat z_1 m_0-\widehat z_2 h-\widehat z_b(m_0-x_b)-\tau\rho .\qquad\text{(J)}
```
If the cap vanishes two distinct points force the direction entropy and all terms to vanish. Using $\rho=0$ proves the next (B) before rounding. This argument did not require a choice of $w,b,\lambda$ depending on entropy.

For the next observation use the unrestricted minimizing corner of §2. Use (J) at every $s$, and discard the nonnegative saving in $m_0-x_b$. The ordinary pair deficit $\rho$ of that corner is valid in (J). Use the second inequality of (6), with the old row 1. This gives
```math
y\le \frac{(1+2j-i+\widehat z_1)m_0-(3j-i+\widehat z_2)h}{1-j}
-\frac{\tau-i}{1-j}\rho .
```
Here $y=H(P_{c1}+lD_3)$ in the original corner. Since $\tau-i\ge6(1-j)$ and $\ell\le\rho$, this proves the next (C) by the same fourth-line construction as in §3. It proves the scalar and observation bounds there with unrounded coefficients
```math
a^+=1+(1+2j-i+\widehat z_1)/(1-j),\qquad
d^+=1+(3j-i+\widehat z_2)/(1-j).
```
This reasoning also supplies the whole observation in property 2, which will be needed to renew the other rows. Given a fresh direction $D_0$ at the selected point, $H(N\mid D_0)=h-q$. For either measurement and nonzero $\kappa$ use $V=N+\kappa X_{\ast}$ and the same $l,v'$ as in §3, taking $l=1/\alpha$. Both $l$ and $1/l$ have height at most $2K^2$ outside the two excluded times. Therefore
```math
H(V,P_{v'0})\le m+H(N+C/l)\le h+S-6q,\qquad
H(V)=h-q+T .
```
The conditional cap is at most $S-5q-T\le S-T$. This uses the same $c,N$ for both measurements. In (C), $C$ also equals the point of the fresh line at time $c$.

Update rows 1 and 2 exactly by (9)–(11) using the **old** $a,d,j,i,t_2,b_2,f_2$. Keep the seed $B,C_0$ as unused bookkeeping coordinates. No rows from the new level are used in their own proof.

Use the original rounding rule for $a,d,D_{\ast},E,F,G,R_0$ in §3, and round $\widehat z_1$ up, $\widehat z_2,\widehat z_b$ down at the same scale. Only the rounded coefficients are passed to the next step. This weakens (B) since $m_0,h,m_0-x_b\ge0$. The exact unrounded quantities were used in (J) for the calculation of this step's $a^+,d^+$.

## 9. Uniformity and size

Use the rational height of the reduced numerator and positive denominator, taking the maximum. Heights of products are at most the products of heights. For sums a factor two suffices on top of the product. Using common denominators in (3) gives
```math
\mathrm{ht}(t)\le 3\mathrm{ht}(w)\mathrm{ht}(b)
\mathrm{ht}(g)\mathrm{ht}(\lambda),
\qquad
\mathrm{ht}(r)\le 3\mathrm{ht}(c)\mathrm{ht}(w)
\mathrm{ht}(s).
```

**Ordinary seed.** At a step of §3 let $W_0=Q_n(2j_0+6)$. Treat 0 as an additional forbidden time. Choose $w,b$ of height at most $W_0$ and $c$ of height at most $12W_0^4K^2$ for the minimizing triple. For the scalar output alone use $6W_0^4$ and $l=1$. The candidates are nonempty because the base gives more than enough distinct integers. In the observation proof $l$ runs over all nonzero times of height at most $2K^2$. Both $s$ and $g$ run through height $W_0$. Exclude $0,-1$ and forbidden preimages of $r$ for $s$. Exclude $b,b+\lambda$, forbidden $g$ and forbidden preimages of $t$ for $g$. There are at most $j_0+3$ and $2j_0+4$ exclusions respectively. As $\mathrm{ht}(\lambda)\le2W_0\mathrm{ht}(l)$, the solved $t$ is inside the chosen range of $c$. Also $g\ne b$ and $t\ne b$, so $(b;t,g)$ is a candidate. The original points $r$, $w+s$, $c+(c-w)s$, $c+t'$ and $ct'$ for $\mathrm{ht}(t')\le K$ fit in $36W_0^7 K^3$. For output alone the first three fit in $36W_0^7$. All maps whose forbidden preimages are counted are nonconstant.

For (9)–(11) use $K=W_0^2$, with $s,t$ of height at most $W_0$. This covers $-1/s$ and $t/s$. The previous observation needs at most $Q_n(j_0)W_0^6\le W_0^7$. The other old rows use at most $W_0$ and at most $j_0+3$ exceptions, including the omitted zero times. This justifies the induction.

The seed requires $Q_{44}(2^{30})\lt P_0$. To see this, iterating the change of exception count $j_0\mapsto2j_0+6$ gives $(2^{30}+6)2^{44}-6$. Its base height after adding four is below $2^{75}$. Charging 6 bits for the factor 36 at each step bounds the logarithm in base two by $82\cdot7^{44}\lt 2^{160}$. For the initial (B) use a fixed $w,b,\lambda$ up to height $K$, and solve (3) for $t$ with $g$ of height at most $Q_{44}(2J_0+6)$. This latter height also fits $P_0$ with ample room, since the base costs at most 76 bits with the extra change of exception count. The solved $t$ costs at most $3K^3Q_{44}(2J_0+6)$, and the translated outer times at most $2KQ_{44}(2J_0+6)$. Thus the seed has the required scope. The seed version of (C) and its translated point lists follow from the minimizing construction in the seed calculation above.

For a new step let $P=P_\nu$, $P_{\nu+1}=P^{256}$ and $j_0\le J_{\nu+1}$. In the following calls the old claims at $P$ are used with at most $\max(42,3j_0+9)$ exceptions, within $J_\nu=4J_{\nu+1}$.

1. For the new (B) let the supplied $w,b,\lambda$ have height at most $K$. In the first cut take $g$ up to $P^{50}$ and exclude $b,b+\lambda$, the forbidden inputs and their preimages under the injective solved-time map. The solved $t$ costs at most $3K^3P^{50}$. The fresh outer times $w+s$ cost at most $2KP$. The graph under $Z$ is available at height $P^{50}$ with at most $2j_0+2$ exclusions.
2. In (F)–(H) use the old (C) with parameter $K'=P^{14}$, consuming only $P(K')^3=P^{43}$. The resulting translations $C+tX$ are ordinary up to $K'$ apart from the preimages already counted. The outer sample uses $\eta$ of height at most $P^2$. Apply the scalar bound with $s$ up to $P$, excluding zero and the forbidden preimages of $r=-1/(\eta s)$ as well as forbidden $w+s$. The union costs at most $3j_0+5$ exceptions, still at most $J_\nu$. The time $r$ costs at most $P^3$ and $1-r/t$ has height at most $2P^3K'\le2(K')^2$.
3. In (G) take $t$ up to $K'$ with the original translated exceptions and $0,r$ omitted. Reinsert $r$ with its own bound. Choose any allowed $w\ne r$ up to $P$ in (E). The inner sample supplies a reciprocal multiplier of height at most $P^2$. Thus the old (B) with parameter $P^3$ needs only $P^{10}\le K'$. All shifts used by the samples fit $P^2$ by the same reasoning as in §4. The value of $r$ is fixed before the new pair is drawn.
4. For the next scalar or observation claim take $w,b$ up to $P^{50}$ and $c$ up to $12P^{200}K^2$ in the unrestricted minimum. In the observation case use $l$ up to $2K^2$, $s$ up to $P$, $g$ up to $P^{50}$. Then $\lambda$ costs at most $4PK^2$ and the solved $t$ at most $12P^{151}K^2$. Consequently $(b;t,g)$ is in the minimizing family. The shifted time $c+(c-w)s$ costs at most $36P^{251}K^2$, and $c+t',ct'$ with $t'$ up to $K$ cost at most $24P^{200}K^3$. All these fit $P^{256}K^3$. For scalar output put $l=1$ and use the minimum up to $6P^{200}$ for $c$ instead. Forbid zero as well as the original exceptions when constructing the minimum. The first graph then has at most $2j_0+4$ exclusions. Steps 2 and 3 still apply with at most $3j_0+6$ exclusions for the scalar choice and at most $2j_0+6$ on the shifted point list. The new family is chosen before $l$ or any sample multiplier.
5. For rows 1,2 we need only the old observation with parameter $P^2$, costing $P^7$, and the shifted and auxiliary inputs described in §3.

Each list here is chosen inside sets fixed by the height and the original exceptions. A sample estimate and each scalar bound choose an index using a conditional law averaged over the conditioning variables. Thus the computation never requires different directions for different sampled values.

## 10. Numerical results

Exact arithmetic verifies all transitions, the positive coefficients in (I), the requirements $a_k+c_k\lt 1$ and $\tau-i\ge6(1-j)$, the outward rounding and the height estimates. The exact final ratios are as follows.

| Rule | $(n,k)$ | Steps | Exact ratio $(a-1)/d$ | Bound |
|---|---:|---:|---|---:|
| Finite, (13) | (40,15) | 12 | $22914135043401094804065438150949/13701364070269028343822560051558$ | 1.672398086 |
| Homogeneous, (15) | (16,6) | 12 | $192621364456481817136431748101/115178904039022173459960220292$ | 1.672366707 |

## 11. Return to the integer problem

For arbitrary finite-support real variables $X_0,Y_0$, take $D=X_0-Y_0$ and $A=Y_0+(M_0+1)D$. Apply the graph reduction of §2. For $t=a/q$ the point is
```math
A+tD=(M_0+1+t)\big(X_0+((M_0+1+t)^{-1}-1)Y_0\big).
```
The multiplier is nonzero. After clearing denominators the direction belongs to $\mathcal X$ from §1. Using the scalar estimate at the last state in §10 proves (1). The finite variant follows in the same way from its own last ratio. For a finite nonempty $G$ choose one representative pair for each distinct difference and choose uniformly among them. The difference entropy is the log of the number of differences. Each point entropy is at most the log of the corresponding projection size. Exponentiating gives AK with implied constant one for this fixed set. The empty case is immediate.
