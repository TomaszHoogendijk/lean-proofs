# Sums from differences

_The Lean files in this folder check every step. The [README](README.md) says who did what. The proof has three parts, and each part builds on the ones before it. Small edits to the original text are listed at the end._

## Part I. Sums from differences using five conditional copies

### Theorem

For a finite subset $A$ of an abelian group with $n=|A|\ge2$, write $S=|A+A|$ and $D=|A-A|$. Then
```math
\boxed{\displaystyle S\le D^{\,4/3-2/1377}=D^{1834/1377}.}
```

Choose one ordered representative of each sum. Starting with a random representative, move each endpoint while keeping the other fixed. If the exponent were close to $4/3$, the two moves together would reveal a substantial amount about the starting pair. But one move alone shares almost all its information with a difference, and five conditional copies force an upper bound incompatible with this requirement. All steps are given below.

Sections 1–6 give a saving of $1/801$. Sections 7–9 improve it by applying the same five-copy inequality conditional on one endpoint. The key extra observation is $X-C+Y$, which recovers a different selected sum from the one in §2.

#### Where the direction changes

In the forward direction, translating both endpoints by the same element leaves the decoding difference unchanged. In the reverse direction, subtracting the same element twice produces two small differences, but their sum still contains twice that element. Section 1 uses a subset of minimal growth.

For a collision $b-e=c-d$, the crossed observations $p=b-c=e-d$ and $r=b+d=c+e$ give two decodable sums $p+r=b+e,\ r-p=c+d$. A forward recovery using $F=a-r$ now fails. Though $F+b=a-d$ is a difference, $d+F=a-b$ need not decode $(b,a)$. Changing to $F=-a-r$ gives $d+F=-a-b$, but $F+b=-a-d$ lies in a reflected sumset.

There is also a specific obstruction to applying the [one-collision forward proof](../freiman-pigarev/PROOF.md). Reflect the second part of the sum graph so cross differences decode. The general translated square (T1) survives. In (S4), though, $P+e=a+d$ and $R+c=z+b$ are sums of two reflected elements and two original elements, respectively. The same issue occurs in (S7) for $J+d=z+b,\ J+e=z+c$. Their support sizes are not controlled by $D$.

Here two copies share a neighbor and a difference (§2). A fresh partner controls a pair that might be a nonedge (§3). The last recovery in §4 is $R-(X-Y')=C'+Y$, a selected sum. In §5 we hold $Y',X-Y'$ fixed and redraw a move five times. A single move can be run backwards because its two representations are exchangeable. Transposition exchanges the two endpoints throughout. We never need the two moved endpoints to form an edge.

### 1. Entropy and the classical bound

All logarithms and Shannon entropies have base $n$. Write $I(U;V)=H(U)+H(V)-H(U,V)$, and similarly under conditioning. We use the chain rule, the entropy bound by log support size, and the fact that conditioning reduces entropy. Two lists that each give an observation $K$ and jointly give an observation $J$ satisfy
```math
H(U)+H(V)\ge H(K)+H(J).
```
Indeed condition on $K$ and use subadditivity. The same rule holds with further conditioning. Duplicating $U$ given $V$ means sampling $U'$ independently with the conditional law of $U$ given $V$. Then $H(U,U',V)=2H(U,V)-H(V)$.

Let $(X,Y)$ be uniform on the selected edges of $\Gamma\subseteq A^2$, and put $g=\log S,\ s=\log D$.

For the classical bound $nS\le D^2$, use the minimal-growth argument of [Petridis, Theorem 3.1](https://arxiv.org/abs/1101.3507). Choose nonempty $V\subseteq A$ minimizing $k=|V-A|/|V|\le D/n$. Form $V-A$ by adding the translates $V-a$ in any order. At step $a$, let $E\subseteq V$ consist of those $v$ for which $v-a$ is new. In the parallel union of the translates $(V-A)-a$, all of $((V\setminus E)-A)-a$ has appeared already. Indeed, each old $v-a$ equals some earlier $v'-a'$, and we can subtract the same element of $A$. Thus the increase is at most $|V-A|-|(V\setminus E)-A|\le k|E|$, using minimality or the empty complement. Summing and taking one translate of $-(A+A)$ gives
```math
S\le |V-A-A|\le k|V-A|=k^2|V|\le D^2/n .
```
Together with $S\le n^2$, this gives $S^3\le D^4$. Set
```math
\sigma=2-g,\quad\theta=2s-1-g,\quad \lambda=2-s-2\sigma .
```
Then $\sigma,\theta\ge0$, $4s-3g=\sigma+2\theta$, and $i=I(X;Y)\le\sigma$.

### 2. A move at one endpoint

Duplicate $X$ given $Y$, calling the copy $C$. Define
```math
D_0=X-Y,\qquad F=X-C,\qquad L=C+Y-X=C-D_0=Y-F .
```
Write $t=H(X,Y,C)=2g-H(Y)\ge3-2\sigma$. Since $L+X=C+Y$ decodes the edge $C,Y$, we have $H(L)\ge t-1$. Also $H(C,Y,L)=t,\ H(C,L)=H(C,D_0),\ H(Y,L)=H(Y,F)$. Consequently
```math
\begin{aligned}
I(C;Y\mid L)&\le2+2s-t-H(L)\le3\sigma+\theta,\\ H(C\mid Y,L)&\ge t-1-s\ge\lambda .
\end{aligned}\qquad\text{(R1)}
```

Duplicate $C$ given $Y,L$, calling the copy $C'$, and set
```math
p=C-C',\qquad X'=X-p=C'+Y-L .
```
Equivalently $(X,C)$ and $(X',C')$ are independent draws given $Y,F$. The four ordered pairs formed by $X,C,X',C'$ with $Y$ are all uniform edges. They share the second endpoint. The displacement $p$ obeys $H(p\mid X,Y,C)=H(C\mid Y,L)\ge\lambda$.

Put
```math
\mu=H(p\mid X,Y),\quad M_p=I(X,Y;p),\quad
j_p=I(Y;p),\quad l_p=I(Y;p\mid X).
```
We need
```math
\boxed{\begin{aligned}
I(X,C,p;Y)&\le4i, & M_p&\le\mu-\lambda+j_p,\\ H(p\mid D_0)&\le\mu+4\sigma+\theta .
\end{aligned}}\qquad\text{(R2)}
```
For the first bound $X,C,p$ is equivalent to the two pairs with common $F$. Hence
```math
H(X,C,p)\le2H(X,C)-H(F),\qquad
H(X,C,p\mid Y)=2H(X,C\mid Y)-H(F\mid Y) .
```
Subtract and use $I(X,C;Y)\le2i$, since $X,C$ are independent given $Y$.

Swapping $X,C$ and simultaneously $X',C'$ preserves the law and $p$. Indeed $X,C$ are independent with the same law given $Y$, and the swap takes their shared $F$ to $-F$. Thus
```math
H(p\mid Y)+2H(X\mid Y)+\lambda
\le H(p\mid Y)+H(X,C,p\mid Y)\le 2H(X,p\mid Y).
```
This gives $H(p\mid Y)\le2\mu-\lambda$ and hence the second bound of (R2).

For the last bound $C,C',L$ give $D_0,p$, and $X=Y+C-L$. Therefore
```math
\begin{aligned}
H(X\mid D_0,p)&\ge H(Y\mid C,C',L)\\ &\ge H(Y\mid C,L)-3\sigma-\theta\\ &\ge t-1-H(D_0)-3\sigma-\theta .
\end{aligned}
```
Indeed $I(C';Y\mid C,L)\le I(C';Y\mid L)=I(C;Y\mid L)$ by the copy and (R1). Now $H(X\mid D_0)=g-H(D_0)$, so
```math
H(p\mid D_0)-\mu=I(p;X\mid D_0)\le g-t+1+3\sigma+\theta\le4\sigma+\theta.
```

Apply exactly this construction to the transposed graph at $Y$. It negates $D_0$, preserving its entropy. Call the displacement $q$, the moved endpoint $Y'=Y-q$, and use $\nu,M_q,j_q,l_q$ for the corresponding quantities. In particular $M_q=I(X,Y;q),\ j_q=I(X;q),\ l_q=I(X;q\mid Y),\ \nu=H(q\mid X,Y)$. Sample the two moves including their witnesses independently given $X,Y$. Write
```math
2m=M_p+M_q,\quad 2j=j_p+j_q,\quad 2l=l_p+l_q .
```

### 3. Two ways to use a fresh graph partner

Suppose $V,W$ are $A$-valued with $V$ distributed as $X$. Draw $Z$ from the law of $Y$ given $X=V$, independently of $W$ given $V$. Although $(V,W)$ need not be an edge, $(V,Z)$ is. Thus $(V+W)-(W-Z)=V+Z$ decodes $V,Z$ and then $W$. We get
```math
H(V,W\mid V+W)+H(Y\mid X)=H(W-Z\mid V+W)\le s .\qquad\text{(R3)}
```

First $X+C'=X'+C$. Therefore
```math
\begin{aligned}
H(X,C'\mid Y)
&=H(X,C,p\mid Y)-H(X',C\mid X,C',Y)\\ &\ge 2H(X\mid Y)+\lambda-s+H(Y\mid X)
\ge2-4\sigma-\theta .
\end{aligned}\qquad\text{(R4)}
```
The two crossed pairs together determine exactly $X,C,p$. For the inequality use (R3) on $X',C$ and then $H(X\mid Y),H(Y\mid X)\ge g-1$.

Second, given $p$ draw $U,V$ independently from the law of $X$ given $p$. Set $U'=U-p,\ V'=V-p$. All four entries have the same marginal law as $X$ because $X'$ does. We have $K=U+V'=V+U'$. These two pairs together give $U,V,p$. Thus
```math
\begin{aligned}
2H(X,p)-H(p)
&=H(U,V,p)\le 2H(X)+H(V,U'\mid K)\\ &\le2H(X)+s-H(Y\mid X).
\end{aligned}
```
The last step uses (R3) again. Since $H(X,p)=H(X)+\mu+l_p$ and $H(p)=\mu+M_p$, we obtain
```math
2l_p\le s-H(Y\mid X)+M_p-\mu
\le s-1+\sigma-\lambda+j_p=2\sigma+\theta+j_p.
```
Averaging with the transposed inequality gives the first of the bounds
```math
\boxed{2l\le2\sigma+\theta+j,\qquad j\le4\sigma.}\qquad\text{(R5)}
```
The second inequality follows by data processing from (R2) and its transpose.

#### Example: two moves for a three-element set

For $A=\lbrace 0,1,3\rbrace$ represent the sums by the three diagonal pairs and $(0,1),(1,3),(3,0)$. One outcome of §2 starts at $X=0,\ Y=1$. Choose $C=0$ and its moved value $C'=1$. Take $X'=1,\ Y'=0$. The selected edges used in §4 lie on three corners of the square.
```math
\begin{array}{c|cc}
&Y=1&Y'=0\\ \hline
X=0 &\times&\times\\ X'=1&\times&
\end{array}
\qquad
\begin{aligned}
p&=X-X'=-1, & q&=Y-Y'=1,\\ U&=X+q=1,&R&=U+C'=2 .
\end{aligned}
```
Here $(X',Y')=(1,0)$ is absent. The last subtraction in §4 gives $R-(X-Y')=2=C'+Y$, which does determine the selected pair $(1,1)$.

### 4. The moves must reveal information

Put
```math
U=X+q,\qquad V=X-Y',\qquad U=Y+V .
```
Write
```math
z_q=I(Y';U)+I(Y;q\mid U),\qquad z=(z_p+z_q)/2 ,
```
where $z_p$ denotes the corresponding expression after transposition. We will prove
```math
\boxed{4m\ge1-27\sigma-7\theta+2j+2z.}\qquad\text{(R6)}
```

Use the moved witness $C'$ and define
```math
W=-Y'-p,\qquad N=W+X+C,\qquad R=U+C'=N+Y .
```
The last equality uses $X+C'=X'+C$. From $U,Y'$ we recover $X,Y$ because $U+Y'=X+Y$. Also $X'-W=X+Y'$ decodes $X,Y'$, so $X',W$ recover $p$. Consequently
```math
\begin{aligned}
H(U)+H(Y')&=g+\nu+I(Y';U),\\ H(W)+H(X')&\ge H(X,Y',p)\ge g+\mu .
\end{aligned}
```
Indeed $H(p\mid X,Y')\ge H(p\mid X,Y,Y')=\mu$ by independent sampling of the moves given the original edge. Since $H(Y')=H(Y)$ and $H(X')=H(C')$, we have
```math
2g+\nu+\mu+I(Y';U)\le H(U)+H(W)+H(C')+H(Y).\qquad\text{(R7)}
```

For three variables let their total correlation be the sum of their individual entropies minus their joint entropy. It is the mutual information of any two plus the information of the third with their pair. Applying a function to one entry cannot increase it. Let $t_1,t_2$ be the total correlations of $W,X,C$ and $U,C',Y$, respectively. We claim
```math
\begin{aligned}
t_1&\le2i+H(p)-\lambda,\\ t_2+I(Y;q\mid U)&\le4\sigma+\theta+M_q-j_q,\\ I(R;Y)&\le4i+M_q-j_q .
\end{aligned}\qquad\text{(R8)}
```

For $t_1$ use the pair $Y',p$ in place of its function $W$. Thus
```math
\begin{aligned}
t_1&\le I(X;Y',p)+I(C;X,Y',p),\\ I(X;Y',p)&\le i+I(X,Y';p)\le i+M_p,\\ I(C;X,Y',p)&\le I(C;X,Y,p)=i+\mu-H(p\mid X,Y,C).
\end{aligned}
```
Indeed $X,Y'$ have the original edge law. Also $Y'$ is generated from $X,Y$ independently of $C,p$ given $X,Y$, and $C,X$ are independent given $Y$. Use $M_p+\mu=H(p)$ and (R1).

For $t_2=I(U;Y)+I(C';U,Y)$, use
```math
\begin{aligned}
I(U;Y)+I(Y;q\mid U)&=I(X,q;Y)=i+M_q-j_q,\\ I(C';U,Y)&\le I(C';X,q,Y)=I(C';X,Y).
\end{aligned}
```
Adding and using (R4) works because $i+I(C';X,Y)=H(X)+H(C')-H(X,C'\mid Y)$. Finally $R$ is a function of $X,C,p,q$, so
```math
\begin{aligned}
I(R;Y)&\le I(X,C,p;Y)+I(q;Y\mid X,C,p)\\ &=I(X,C,p;Y)+M_q-I(q;X,C,p)\le4i+M_q-j_q .
\end{aligned}
```
Here the equality uses conditional independence of $q$ and $C,p$ given $X,Y$. The last step uses (R2).

Both $W+X=X'-Y'$ and $W+C=C'-Y'$ are differences in $A-A$. The lists $W+X,C$ and $W+C,X$ both give $N$ and jointly give $W,X,C$. Thus
```math
H(N)+H(W,X,C)\le2s+H(C)+H(X),\qquad H(N)\le2s-H(W)+t_1 .
```
We have $H(R\mid Y)=H(N\mid Y)$, so $H(R)\le H(N)+I(R;Y)$. Finally
```math
R-V=C'+Y
```
is an edge sum, hence $R,V$ determine $C',Y$ and $U=R-C'$. As a result
```math
\begin{aligned}
H(U)+H(C')+H(Y)&=H(U,C',Y)+t_2\le H(R)+s+t_2,\\ H(U)+H(W)+H(C')+H(Y)&\le3s+t_1+t_2+I(R;Y).
\end{aligned}
```
Compare with (R7) and insert (R8). Use $H(p)=\mu+M_p,\ i\le\sigma$, and $M_q-j_q\le\nu-\lambda$ from the transposed (R2) on one of its two occurrences. This leaves
```math
2g+2\lambda+z_q\le3s+10\sigma+\theta+M_p+M_q-j_q .
```
Average with the transposed inequality and use $4g+4\lambda-6s=1-7\sigma-5\theta$ to prove (R6).

### 5. Five copies give an upper bound

We first give the needed information inequality, a case of a family of Matúš. See [Kaced and Romashchenko, Theorem 2, formula (ii) in the proof](https://arxiv.org/pdf/1207.5742#page=8). This argument proves the particular inequality directly.

Take any finite random variables $B,V,q,U$, and set
```math
c=I(B;q\mid V)+I(V;q\mid B),\qquad b=I(B;U)+I(V;q\mid U).
```
We claim
```math
\boxed{5I(B,V;q)\le I(B;V)+4b+15c.}\qquad\text{(R9)}
```
Given $B,V$, draw five independent copies $(U_k,q_k)$ of $(U,q)$. Write $Z_h=(q_1,\ldots,q_h)$, with $Z_0$ empty. For either $F=B$ or $F=V$,
```math
I(B,V;Z_h\mid F)\le hI(B,V;q\mid F)
```
by subadditivity given $F$ and independence given $B,V$. For $k=h+1$, the chain rule gives
```math
\begin{aligned}
I(Z_h;U_k)&\le I(B;U_k)+I(Z_h;V\mid B),\\ I(Z_h;q_k\mid U_k)&\le I(V;q_k\mid U_k)+I(Z_h;B\mid V).
\end{aligned}
```
For the first line insert $B$ into the first argument and use independence given $B,V$. For the second, inserting $V$ costs at most an extra $I(Z_h;q_k\mid U_k,V)$, which is at most $I(Z_h;U_k,q_k\mid V)\le I(Z_h;B\mid V)$. Hence $I(Z_h;q_k)\le b+hc$ for $1\le h\le4$, and for $h=0$ it is zero.

Since $I(B,V;q_k\mid Z_h)=I(B,V;q)-I(Z_h;q_k)$, summing gives
```math
I(B,V;Z_5)\ge5I(B,V;q)-4b-10c.
```
Also
```math
I(B,V;Z_5)\le I(B;V)+I(V;Z_5\mid B)+I(B;Z_5\mid V)\le I(B;V)+5c .
```
The slack in the first inequality is $I(B;V\mid Z_5)$. This proves (R9).

Apply (R9) with $B=Y'$, keeping $V=X-Y',\ U=X+q=Y+V$. Then $B,V$ and $X,Y'$ determine each other. In the move at $Y$, the two pairs with a common difference are exchangeable, so $(X,Y',-q)$ has the law of $(X,Y,q)$. Consequently $I(B,V;q)=M_q$, and
```math
\begin{aligned}
I(B;V)&=H(Y)+H(V)-g\le1+s-g,\\ I(V;q\mid B)&=I(X;q\mid Y')=l_q,\\ I(B;q\mid V)&=H(q\mid D_0)-\nu\le4\sigma+\theta .
\end{aligned}
```
The last inequality is the transposed (R2), since negating a difference preserves its entropy. Given $U$, the variables $V$ and $Y$ determine one another, so $b=z_q$. Averaging (R9) in the two orientations gives
```math
\boxed{5m\le1+s-g+4z+15(4\sigma+\theta+l).}\qquad\text{(R10)}
```

The same quantity $z_q$ that appeared on the lower side of §4 has a short upper estimate. Use $H(U,Y)=H(V,Y)$, $H(U,Y')=g+\nu$ and the identity involving $I(U;Y)$ from (R8). Then
```math
\begin{aligned}
z_q
&=H(V,Y)-g-\nu+i+M_q-j_q\\ &\le1+s-g+i-\lambda\le3\sigma+\theta .
\end{aligned}
```
Thus $z\le3\sigma+\theta$.

### 6. The first exponent

Use five copies of (R6) and four of (R10) to eliminate $m$. Since $2s=3+\theta-\sigma$,
```math
3\le377\sigma+97\theta+60l-10j+6z.
```
By (R5), $2l\le2\sigma+\theta+j$, and by (R2), $j\le4i\le4\sigma$. Together with $z\le3\sigma+\theta$ these give
```math
3\le535\sigma+133\theta,\qquad
2s\le534\sigma+134\theta\le534(4s-3g).
```
This rearranges to $g\le(4/3-1/801)s$.

### 7. A sharper estimate for the same two moves

We now keep some of the information discarded in §§2–5. Write
```math
\begin{aligned}
&x=H(X),\quad y=H(Y),\quad d=H(p\mid X,Y,C),\\ &A_0=1+s-g,\qquad E=4\sigma+\theta,\\ &z_{1q}=I(Y';U),\quad z_{2q}=I(Y;q\mid U),\quad z_q=z_{1q}+z_{2q},\\ &w_p=I(X;C'\mid Y),\qquad \delta_p=I(X;C\mid Y,p),\\ &k_p=I(p;Y'),\quad\epsilon_p=I(p;Y\mid X,Y'),\quad K_p=k_p+2\epsilon_p .
\end{aligned}
```
As before, subscripts $p,q$ interchange upon transposition. An unsubscripted $w,\delta,K$, or $z_2$, is the average over the two orientations.

The symmetry in §2 gives $H(X,p\mid Y)=H(C,p\mid Y)=H(X\mid Y)+\mu$. Expanding $\delta_p$ and using the independence of $X,C$ given $Y$ gives
```math
\delta_p=2\mu-d-H(p\mid Y)=\mu-d-M_p+j_p .
```
In particular $\nu\ge\lambda+M_q-j_q+\delta_q$ by transposition. In §3 we could keep $d$ in place of $\lambda$ when deriving (R4). Since $H(X,C'\mid Y)=2H(X\mid Y)-w_p$, we have
```math
w_p\le s-H(Y\mid X)-d\le2\sigma+\theta .
```
We also need a relation between one move and the other moved endpoint. As $Y',q$ give $Y$,
```math
\begin{aligned}
j_p&\le I(p;Y',q)=k_p+I(p;q\mid Y')\\ &\le k_p+I(X;q\mid Y')+I(p;q\mid X,Y')=k_p+l_q+\epsilon_p .
\end{aligned}
```
Here reversal of the $Y$ move gives $I(X;q\mid Y')=l_q$ without conditioning on $p$. Given $Y'$, knowing $q$ is equivalent to knowing $Y$. Thus
```math
j\le l+K .\qquad\text{(R11)}
```

In §4 the equality $H(X',W)=H(X,Y',p)=g+\mu+\epsilon_p$ adds $\epsilon_p$ to the lower bound (R7). We also have $I(X;Y',p)=i+M_p-\epsilon_p-k_p$. Repeat the estimates for $t_1,t_2$, this time using $I(C';X,Y)=i+w_p$ and bounding $I(R;Y)$ from $R=U+C'$. This gives
```math
\begin{aligned}
t_1&\le2i+H(p)-d-\epsilon_p-k_p,\\ t_2+z_{2q}&\le2i+w_p+M_q-j_q,\\ I(R;Y)&\le I(U,C';Y)=t_2-I(U;C')\le t_2 .
\end{aligned}
```
Thus $t_2$ can be used twice in the upper bound of §4. Comparing with the new lower bound gives
```math
2g+d+\nu+z_q+z_{2q}+K_p
\le3s+6i+2w_p+M_p+2M_q-2j_q .
```
Use $d\ge\lambda,\ \nu\ge\lambda+M_q-j_q+\delta_q,\ i\le\sigma$, and average as in (R6). We get
```math
\boxed{4m\ge1-19\sigma-5\theta+2j+2(z+z_2)+2K+2\delta-4w .}\qquad\text{(R12)}
```

### 8. Five copies with one endpoint fixed

Apply (R9) separately for each value of $X$ of positive probability, then average. Use the four entries
```math
(B,V,q,U)\ \longleftarrow\ (C',J,X',P),\qquad J=C'-Y,\quad P=X'-Y .
```
Thus
```math
\begin{aligned}
m_0&=I(C',J;X'\mid X),& a&=I(C';J\mid X),\\ c_1&=I(J;X'\mid X,C'),& c_2&=I(C';X'\mid X,J),\\ b&=I(C';P\mid X)+I(J;X'\mid X,P),\\ 5m_0&\le a+4b+15(c_1+c_2).
\end{aligned}
```
Write $v=I(X;J)$, $t_*=H(X,C,Y,p)=2g-y+d$. Since $C',J$ give $C',Y$, we have $v\le i+w_p$ and $H(C',Y\mid X)=g-i-w_p$. Also
```math
H(X'\mid X)=\mu+l_p,\qquad H(X'\mid X,C',Y)=d+w_p.
```
Indeed $X,X',C',Y$ give precisely $X,C,Y,p$, and replacing $C$ by $C'$ in $X,C,Y$ loses $w_p$. Hence
```math
\begin{aligned}
m_0&=M_p+\delta_p+l_p-j_p-w_p,\\ a&\le A_0+i+w_p-v,\\ c_1&=H(X,C,p)-H(X,C')-d-w_p\le2\sigma+\theta-w_p .
\end{aligned}\qquad\text{(R13)}
```
For $a$, use $H(C'\mid X)\le1,\ H(J\mid X)\le s-v$. For $c_1$, use
$H(X,C,p)-H(X,C')=H(X',C\mid X,C')\le H(X',C\mid X'+C)$
and apply (R3).

#### The shared observation with the opposite sign

Put $D_C=C-Y$ and $\bar L=X-C+Y$. The sign is important. Now $\bar L+C=X+Y$ decodes $X,Y$, so $H(\bar L)\ge2g-y-x$. The two lists
```math
(X,D_C),\qquad (X',J)
```
have the same law by the two draws given $Y,F$. Both give $\bar L=X-D_C=X'-J$, and together give exactly $X,X',J$, since $D_C=J+p$. The rule of §1 yields
```math
H(X,X',J)\le2H(X',J)-H(\bar L)
\le3x+2H(J)-2g+y .
```
As $H(X'\mid X,C',J)=d+w_p$, this gives
```math
\begin{aligned}
c_2&=H(X,X',J)-H(X,J)-d-w_p,\\ c_2+i+w_p-v&\le2x+H(J)-2g+y+i-d\le E .
\end{aligned}\qquad\text{(R14)}
```
For the last inequality use $x,y\le1,\ H(J)\le s,\ d\ge\lambda,\ i\le\sigma$. In particular the excess $i+w_p-v\ge0$ in $a$ is paid for by (R14).

#### Accounting for the auxiliary entry

Let $H_0=Y+p=X-P$, so $z_{1p}=I(X';H_0),\ z_{2p}=I(X;p\mid H_0)$. We have
```math
\begin{aligned}
H(X,C',P)&=t_*,& H(X,P,J)&=H(X,C,H_0),\\ H(X,P,X')&=g+\mu,& H(X,P,J,X')&=t_* .
\end{aligned}
```
Indeed $X+C'-P=C+Y$ decodes $C,Y$, $J-P=C-X$, and $X',P$ give $Y$. Expanding $b$ gives
```math
b=H(X,C')+H(X,C,H_0)-x+g+\mu-2t_* .
```
By the simultaneous swap in §2, $X,H_0$ and $C,H_0$ have the same law. Since $X'+H_0=X+Y$ decodes $X,Y$,
```math
\begin{aligned}
H(H_0)&=g+\mu-x+z_{1p},\\ H(X,C,H_0)&\le2H(X,H_0)-H(H_0)=2H(X,P)-H(H_0).
\end{aligned}
```
The identity for $z_q$ at the end of §5, transposed, gives $H(X,P)=g+\mu-i-M_p+j_p+z_p$. Using $H(X,C')\le2x$ and $x+y=g+i$ now gives
```math
b\le2x+2H(X,P)-2t_*-z_{1p}=z_p+z_{2p}+2\delta_p .
```
Insert this and (R13)–(R14) in the conditional form of (R9). Since $v\le i+w_p$, we may discard $-14(i+w_p-v)$ on the upper side. Average in the two orientations to get
```math
\boxed{5m\le A_0+90\sigma+30\theta-10w+4(z+z_2)+3\delta-5l+5j .}\qquad\text{(R15)}
```

### 9. The improved exponent

Combine (R10) and (R15) with weights $3,5$, and use $10$ times (R12). The $m,z_2$ terms cancel and we get
```math
10\le8A_0+820\sigma+245\theta+20l+5j+12z-5\delta-10w-20K .
```
By (R11) and (R5),
```math
20l+5j-20K\le40l-15j\le40\sigma+20\theta+5j\le60\sigma+20\theta .
```
Use $2A_0=1+\sigma+\theta,\ z\le3\sigma+\theta$ and $\delta,w\ge0$. We conclude
```math
6\le920\sigma+281\theta,\qquad
12s\le2754\sigma+849\theta\le2754(4s-3g).
```
This proves $g\le(4/3-2/1377)s$.

## Part II. Using the intermediate observations in the reverse proof

### Theorem

With the hypotheses and notation of Part I, for $S=|A+A|$, $D=|A-A|$ we have
```math
\boxed{\displaystyle S\le D^{\,4/3-53/34350}=D^{15249/11450}.}
```
The two intermediate observations $R,N$ in §4 of Part I determine the endpoint $Y$. Here we use eight copies to measure how much else they can jointly reveal about $C'$. The term $I(Y;C'\mid R)$ appears with opposite effects in the two estimates.

### 1. Retaining information at the last recovery

We use entropy in base $|A|$, $g=\log S,\ s=\log D,\ \sigma=2-g,\ \theta=2s-1-g,\ \lambda=2-s-2\sigma,\ A_0=1+s-g$. Recall the uniform sum representative $X,Y$, the two draws $X,C$ and $X',C'$ given $Y,X-C$, and the transposed move $Y'=Y-q$, independent of the first move given $X,Y$. In the orientation displayed here, write
```math
\begin{aligned}
&p=X-X'=C-C',\quad U=X+q,\quad V=X-Y',\quad W=-Y'-p,\\ &R=U+C',\qquad N=V+C'=R-Y,\qquad
A_1=C'-Y',\qquad T=C'+q=A_1+Y,\\ &x=H(X),\qquad y=H(Y),\quad i=I(X;Y),\quad \nu=H(q\mid X,Y).
\end{aligned}
```
Use $M_q,j_q,l_q,z_q,z_{2q},w_p,\delta_q,K_p$ as in §§2, 4 and 7 of Part I. We introduce
```math
\begin{aligned}
&L_1=I(C';V\mid Y),\qquad \Delta_q=\nu-\lambda-M_q+j_q,\\ &\alpha_p=I(Y;C'\mid R),\qquad \beta=I(Y;N),\qquad
\rho=s-H(V\mid R),\qquad U_0=I(U;C').
\end{aligned}
```
Here $L_1\le I(C';X,q\mid Y)=w_p$, and $\Delta_q\ge\delta_q$ by §7 of Part I. Also $\rho\ge0$, since $V$ is a difference. Denote the two-orientation average of $\alpha_p$ by $\alpha$.

For the total correlation $t_2$ of $U,C',Y$, the equalities behind (R8) give
```math
\begin{aligned}
t_2&=2i+M_q-j_q-z_{2q}+L_1,\\ I(Y;R)&=t_2-U_0-\alpha_p .
\end{aligned}\qquad\text{(N1)}
```
Indeed $I(C';U,Y)=i+L_1$ since $U=V+Y$. Also $R,C'$ give precisely $U,C'$. Thus we can retain $\alpha_p$ in the last line of the estimate in §7 of Part I for $I(R;Y)$. The rest of (R12) is unchanged, so
```math
4m\ge1-19\sigma-5\theta+2j+2(z+z_2)+2K+2\delta-4w+2\alpha .\qquad\text{(N2)}
```

We need two more identities. The formula for $z_q$ in §5 of Part I gives
```math
\begin{aligned}
H(Y,V)&=g+\lambda-i+\Delta_q+z_q,\\ I(Y;V)&\le3\sigma+\theta-\Delta_q-z_q.
\end{aligned}
```
The second line uses $y\le1,\ H(V)\le s,\ i\le\sigma$. As $R-V=C'+Y$ is a selected sum, $R,V$ determine $C',Y,V$, with converse. Using $H(C'\mid Y,V)=x-i-L_1$ we obtain
```math
H(R)=g+\lambda-s+x-2i+\Delta_q+z_q-L_1+\rho .\qquad\text{(N3)}
```

### 2. Eight copies

The proof of (R9) with eight copies, using $\sum_{h=1}^7h=28$ and the last eight terms, gives
```math
8 m_0\le a+7b+36(c_1+c_2)
```
for the entries $(R,N,C',A_1)$, where
```math
\begin{aligned}
&m_0=I(R,N;C'),\quad a=I(R;N),\quad b=I(R;A_1)+I(N;C'\mid A_1),\\ &c_1=I(N;C'\mid R),\qquad c_2=I(R;C'\mid N).
\end{aligned}
```
These quantities satisfy
```math
\begin{aligned}
a&=H(R)-y+\beta,\qquad c_1=\alpha_p,\\ c_2&=i+L_1+I(V;Y)-I(V;C')-\beta,\\ m_0&=g-s-i-M_q+j_q-L_1+z_{2q}+U_0+\alpha_p+\rho .
\end{aligned}\qquad\text{(N4)}
```
For $a,c_1$ use $R-N=Y$. For $c_2$ expand $I(Y;C'\mid N)$ as $I(Y;C',V)-\beta$ and use $N-C'=V$. For $m_0$ the lists $R,N$ and $R,Y$ determine one another, and the same is true of $R,C',Y$ and $U,C',Y$. Hence
```math
m_0=x+H(R)-I(R;Y)+y-H(R,V)
=x+y-s+\rho-I(R;Y).
```
Use $x+y=g+i$ and (N1).

### 3. The auxiliary difference

We claim
```math
b\le z_q+\rho+2w_p-L_1+j_q+i .\qquad\text{(N5)}
```
The following identities use two distinct selected sums,
```math
T+Y'=C'+Y,\qquad R-A_1=X+Y.
```
Neither requires the corner $X',Y'$ to be an edge. Set
```math
C_0=I(q;C'),\quad C_y=I(q;C'\mid Y),\quad e=I(C';Y\mid X,Y'),\quad k_0=I(C';Y').
```
The first decoder gives $H(T,Y')=H(C',Y,q)=g+\nu+l_q-C_y$. Indeed $H(q\mid Y)=\nu+l_q$. By independent sampling given $X,Y$,
```math
I(T;X,Y)\le I(C',q;X,Y)=i+w_p+M_q-C_0 .
```
Since $H(T\mid X,Y)=H(A_1\mid X,Y)$, these give
```math
\begin{aligned}
I(A_1;X,Y)
&\le s-H(T)+I(T;X,Y)\\ &\le s-g+y-\lambda+i+w_p+j_q-l_q-\Delta_q+C_y-C_0 .
\end{aligned}
```
For the second decoder $R,A_1$ give exactly $X,Y,A_1$. Substitute (N3) to get
```math
\begin{aligned}
I(R;A_1)&=H(R)-g+I(A_1;X,Y)\\ &\le z_q+\rho+w_p-L_1+j_q-l_q+C_y-C_0 .
\end{aligned}
```

Now $N=X+A_1$ and $A_1=C'-Y'$. Consequently
```math
\begin{aligned}
I(N;C'\mid A_1)&=I(X;C'\mid A_1)\\ &\le I(X;C',Y')=2i+w_p-e-k_0 .
\end{aligned}
```
Here $I(C';X,Y')=I(C';X,Y)-e=i+w_p-e$, since $I(C';Y'\mid X,Y)=0$, and $X,Y'$ have the original edge law. Finally
```math
l_q-i-C_y+k_0+e+C_0=I(X;Y\mid Y',C')+I(q;C')\ge0 .
```
To see this expand $I(X,C';Y\mid Y')$ in two orders, using $I(X;Y\mid Y')=I(X;q\mid Y')=l_q$ by reversal and $I(C';Y\mid Y')=i+C_y-k_0$. Adding the two estimates proves (N5).

### 4. Collecting the bounds

Apply (N3)–(N5) to the eight-copy inequality and use the estimate for $I(Y;V)$ in §1. The $\rho$ coefficient is $1+7-8=0$. The coefficients of $\beta,\ I(V;C'),\ U_0$ on the upper side are $-35,-36,-8$, respectively. We obtain
```math
\begin{aligned}
8(g-s-M_q)\le{}&
g+\lambda-s+x-y+49i+36(3\sigma+\theta)\\ &+36 L_1+14w_p+28(\alpha_p-z_q)-j_q-35\Delta_q-8z_{2q} .
\end{aligned}
```
Use $i\le\sigma,\ L_1\le w_p,\ \Delta_q\ge\delta_q$. Average with the transposed version, so $x-y$ disappears. Then $2s=3-\sigma+\theta$ gives
```math
3\le159\sigma+39\theta+50w+28(\alpha-z)-j+8m-8z_2-35\delta .\qquad\text{(N6)}
```

Take weights $70,11,53,5$ on (N2), (R10), (R15), (N6), with all nonnegative slacks added. The $m,w,\alpha$ terms cancel, leaving
```math
85\le64A_0+7555\sigma+2300\theta+120j-100l-140K-24z+32z_2-156\delta .
```
By (R11) and (R5), $120j-100l-140K\le40l-20j\le40\sigma+20\theta$. Also $32z_2-24z\le8z\le24\sigma+8\theta$. Using $2A_0=1+\sigma+\theta$ and $\delta\ge0$,
```math
53\le7651\sigma+2360\theta,\qquad
106s\le22900\sigma+7133\theta\le22900(4s-3g).
```
Thus $g\le(4/3-53/34350)s$.

## Part III. Using the moved witness in both orientations

### Theorem

With $S=|A+A|,\ D=|A-A|$ for any finite subset $A$ of an abelian group, $|A|\ge2$, we have
```math
\boxed{\displaystyle S\le D^{\,4/3-106/66495}=D^{29518/22165}.}
```
This refinement uses Parts I and II. A single quantity, $I(X;C'-Y)$, controls the costs of two different applications of the five-copy inequality. Identifying it with the information $C'$ carries about $X-Y$ requires a symmetry of the first move alone.

### 1. The terms we keep

Write $g=\log S,\ s=\log D$ in base $|A|$, and use $\sigma,\theta,i,A_0,E,\lambda$ from §§1 and 7 of Part I. In particular $E=4\sigma+\theta$ here. Use the same moves and the same orientation as in Part II, so
```math
\begin{aligned}
&p=X-X'=C-C',\quad q=Y-Y',\quad
D_0=X-Y,\quad J=C'-Y,\quad V=X-Y',\\ &U=X+q,\quad R=U+C',\quad N=V+C'.
\end{aligned}
```
For this orientation we introduce seven quantities. Omitting the subscript $p$ denotes the average with the transposed version.
```math
\begin{aligned}
&v_p=I(X;J),\qquad h_p=\sigma+w_p-v_p,\qquad
r_p=I(C';V),\qquad u_p=w_p-I(C';V\mid Y),\\ &e_p=I(C';Y\mid X,Y'),\qquad
\gamma_p=I(q;C')+I(X;Y\mid Y',C'),\qquad
K^*_p=k_p+\epsilon_p .
\end{aligned}
```
Here $w_p=I(X;C'\mid Y)$, $k_p=I(p;Y')$, $\epsilon_p=I(p;Y\mid X,Y')$. In particular $K^*$ counts $\epsilon_p$ once. We have $h_p\ge0$ by $v_p\le i+w_p$ in §8 of Part I and $i\le\sigma$. Also $u_p\ge0$ by §1 of Part II. We will use the intermediate step in (R11),
```math
j\le l+K^* .
```

Retain $C_0=I(q;C')$, $C_y=I(q;C'\mid Y)$ and $k_0=I(C';Y')$ within each orientation. The identities from §3 of Part II give
```math
\gamma_p=l_q-i-C_y+k_0+e_p+C_0,\qquad
e_p+k_0\le i+w_p .\qquad\text{(I1)}
```
Indeed $I(C';X,Y')=i+w_p-e_p$. These identities use $I(C';Y'\mid X,Y)=0$, guaranteed by the independent sampling of the moves given $X,Y$.

### 2. Three sharper estimates

#### The comparison of the two total correlations

In §7 of Part I, the estimate on $t_1$ discards $I(C;Y\mid X,Y',p)$ when replacing $I(C;X,Y',p)$ by $I(C;X,Y,p)$. In fact their difference, larger minus smaller, is this quantity by conditional independence. As $C=C'+p$,
```math
\begin{aligned}
\epsilon_p+I(C;Y\mid X,Y',p)
&=I(C',p;Y\mid X,Y')\ge e_p,\\ t_1&\le2i+H(p)-d-k_p-e_p ,
\end{aligned}
```
where $d=H(p\mid X,Y,C)$. The separate $\epsilon_p$ in the lower bound on $H(X',W)$ is unchanged. For $t_2$ use (N1), so $I(C';V\mid Y)=w_p-u_p$ replaces $w_p$ in both occurrences. Thus (N2) becomes
```math
\begin{aligned}
4m\ge{}&1-19\sigma-5\theta+2j+2(z+z_2)+2K^*+2e\\ &+2\delta-4w+2\alpha+4u .
\end{aligned}\qquad\text{(I2)}
```

#### The first conditional witness

In (R14) one has $c_2+h_p\le E$. Indeed the intermediate estimate gives
```math
c_2+\sigma+w_p-v_p\le 2H(X)+H(J)-2g+H(Y)+\sigma-d\le E .
```
In (R13), $a\le A_0+h_p$. Consequently the discarded cost in (R15) can be retained as $14h$, giving
```math
5m\le A_0+90\sigma+30\theta-10w+4(z+z_2)+3\delta-5l+5j-14h .\qquad\text{(I3)}
```

#### Eight copies

In (N4) keep $-I(V;C')=-r_p$ in $c_2$. The calculation of (N5) gives $b\le z_q+\rho+2w_p-L_1+j_q+i-\gamma_p$ before dropping its final term. The eight-copy inequality multiplies these costs by 36 and 7 respectively. Thus (N6) gives
```math
3\le159\sigma+39\theta+50w+28(\alpha-z)-j+8m-8z_2-35\delta-36r-7\gamma .\qquad\text{(I4)}
```

### 3. Five copies with the moved witness fixed

Exchange $(X,C)$ and $(X',C')$ and then interchange the entries within both draws. The first swap preserves the law given $Y,X-C$, and the second negates $X-C$ while preserving the joint law with $Y$. The combined swap shows that $(X,C',Y)$ and $(C',X,Y)$ have the same distribution. Hence
```math
I(C';D_0)=v_p,\qquad I(C';q\mid V)\ge v_p-r_p\qquad\text{(I5)}
```
because $V-q=D_0$. There is no swap made on a law including $Y'$.

Apply (R9) to $Y',V,q,U$ conditional on $C'$, averaging over the conditioning cells. Write $a,b,c_1,c_2,m_0$ for the corresponding entries. They satisfy
```math
\begin{aligned}
m_0&=I(Y',V;q\mid C')=M_q-C_0+e_p,\\ c_1&=I(V;q\mid Y',C')=\gamma_p-C_0,\\ c_2&=I(Y';q\mid V,C')\le E+e_p-v_p+r_p,\\ a&=I(Y';V\mid C')\le A_0+i+w_p-e_p-k_0-r_p .
\end{aligned}\qquad\text{(I6)}
```
Indeed $Y',V$ give $X,Y'$, and $H(q\mid X,Y',C')=\nu-e_p$. Here $H(q\mid X,Y')=\nu$ uses the marginal reversal from §5 of Part I. Also $I(C';q\mid X,Y')=e_p$. For $c_1$ use the equivalence of $q,Y$ given $Y'$. For $c_2$, subtract $\nu-e_p$ from $H(q\mid V)-I(C';q\mid V)$ and use the transposed (R2) and (I5). For $a$ expand the conditional mutual information using $I(C';X,Y')=i+w_p-e_p$.

#### The auxiliary term

We have
```math
\begin{aligned}
b&=I(Y';U\mid C')+I(V;q\mid U,C')\\ &=z_q+i+2w_p-L_1-I(C';X,q)-k_0\\ &\le z_q+i+w_p+u_p-C_0-k_0 .
\end{aligned}
```
For the identity subtract $I(Y';U)+I(V;q\mid U)=z_q$. The difference is
```math
I(C';Y',U)+I(C';U,V,q)-I(C';U,V)-I(C';U,q)-k_0 .
```
The first two lists each give precisely $X,Y,q$, using $Y'+U=X+Y$ to decode in the first. Each of the two mutual informations is $i+w_p$ by independent sampling. The other lists give $Y,V$ and $X,q$, respectively. In particular $I(C';U,V)=i+L_1$.

Insert these bounds into $5m_0\le a+4b+15(c_1+c_2)$, and use $v_p=\sigma+w_p-h_p$. The result is
```math
\begin{aligned}
5M_q\le{}&
A_0+4z_q+5(i+w_p)+4u_p+15(E+\gamma_p+h_p)-15(\sigma+w_p)\\ &+9e_p+14r_p-14C_0-5k_0 .
\end{aligned}
```
Multiply by 11 and replace 130 of the 165 copies of $\gamma_p$ using (I1). The terms involving $C_y,C_0$ are now $-130C_y-24C_0$. Drop them and use $75(e_p+k_0)\le75(i+w_p)$. The coefficient of $i$ is $55-130+75=0$. Average to obtain
```math
\begin{aligned}
55m\le{}&11A_0+44z+495\sigma+165\theta+44u+165h+154r\\ &+35\gamma+130l+154e-35w .
\end{aligned}\qquad\text{(I7)}
```

### 4. Final combination

Use weights $70,2,51,5,1$ on (I2), (R10), (I3), (I4), (I7) respectively. The coefficients of $m,\alpha,\gamma$ cancel. Since $2A_0=1+\sigma+\theta$, we have
```math
\begin{aligned}
53\le{}&7362\sigma+2302\theta+110j-95l-140K^*-24(z-z_2)\\ &-162\delta-236u-549h-26r+14e-15w .
\end{aligned}
```
Here $14e-15w\le14\sigma$ by (I1). Also $`j\le l+K^*`$, and (R5) gives $`l\le2\sigma+\theta+K^*`$. Thus
```math
110j-95l-140K^*\le15l-30K^*\le30\sigma+15\theta .
```
All further terms outside $\sigma,\theta$ have a nonpositive contribution. We obtain
```math
53\le7406\sigma+2317\theta,\qquad
106s\le22165\sigma+7004\theta\le22165(4s-3g).
```
Rearrangement proves $g\le(4/3-106/66495)s$.

## Edits for this page

* The mathematics is written for GitHub. The three original files are joined as Parts I, II and III, with their headings one level lower, a part number in each title and a new title for the page. The heading above the example in Part I is reworded. The status labels of the original files are left out, and the dots of the example table are drawn as crosses.
* References to the other two files are written as Part I and Part II, also where the original said "there" or "that proof". In Part II, "§7" becomes "§7 of Part I" where Part I is meant.
* Links to working files that are not published here are removed, together with the closing section of each part on tests and scope. So is one sentence giving the probability of the outcome in the example, which was not checked independently.
* In the paragraphs before §1 of Part I, the earlier forward proof is called "the forward direction", and the shorter one "the one-collision forward proof", with a link to its page. The reference for the minimal-growth argument links to Petridis's paper instead of the source notes.
