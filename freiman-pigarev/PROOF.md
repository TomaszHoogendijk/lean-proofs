# One collision suffices

_The Lean files in this folder check every step. The [README](README.md) says who did what. Small edits to the original text are listed at the end._

## Theorem

Let $A$ be a finite subset of an abelian group, $n=|A|\ge2$, $D=|A-A|$ and $S=|A+A|$. Then
```math
\boxed{\displaystyle D\le S^{\,4/3-1/912}.}
```
The proof is self-contained. It uses a single collision between equal sums and a square of conditional copies.

## 1. Setup

Choose one ordered representative in $A^2$ of each difference, obtaining a graph $\Gamma$. A difference on an edge determines both endpoints, in their specified order. For a representative $(u,v)$ and $w\in A$, the pair $u+w,v+w$ determines the representative by subtraction and hence also $w$. Thus $nD\le S^2$. Together with $D\le n^2$ this gives $D^3\le S^4$.

All logarithms and Shannon entropies use base $n$. Write
```math
g=\log D,\quad s=\log S,\quad
\sigma=2-g,\quad \theta=2s-1-g.
```
Then $\sigma,\theta\ge0$ and $4s-3g=\sigma+2\theta$.

We will find a sum of the endpoints of a uniform edge and a random translation taking it to another such sum. Near the classical exponent, the translation has entropy at least one up to small errors and reveals very little about the sum. Section 2 shows why that is impossible.

We use the entropy chain rule, $H(X)\le\log|\mathrm{supp}(X)|$, and the fact that conditioning reduces entropy. Set $I(X;Y)=H(X)+H(Y)-H(X,Y)$, with the corresponding conditional definition. If each of two lists gives a common observation and together they give a joint observation, the two list entropies sum to at least those of the two observations. This follows by conditioning on the common observation and using subadditivity. Precisely: if $F$ is a function of $X$ and also of $Y$, and $K$ is a function of $(X,Y)$, then $H(X)+H(Y)\ge H(F)+H(K)$. The rule also holds with further conditioning throughout.

To duplicate $X$ given $V$, sample $X'$ independently with the conditional law of $X$ given $V$. Then $H(X,X',V)=2H(X,V)-H(V)$. Total correlation, the sum of the individual entropies minus their joint entropy, consequently at most doubles on duplicating one entry given all the others. In fact the new total is twice the old total minus the total correlation of the other entries. These statements also hold conditionally.


### Example: one collision for a three-element set

For $A=\lbrace 0,1,3\rbrace$ there are six sums and seven differences. Take the six off-diagonal pairs and $(0,0)$ as representatives of the differences. The construction of §3 can give
```math
(b,c,d,e,a,z)=(1,0,1,0,1,3).
```
The following diagram marks the edges required by the proof. A blank puts no requirement on that position.
```math
\begin{array}{c|ccc}
& d & e & a\\ \hline
c     & \times & & \times\\ b     & & \times &\\ z     & \times & \times & \times
\end{array}
\qquad
\begin{aligned}
b+e&=c+d=1,&p&=b-c=1,\\ B&=c+a=1,&B+p&=b+a=2.
\end{aligned}
```
The pair $(b,a)=(1,1)$ is absent. Nevertheless $b+a$ is a sum in $A+A$. This is why the translated square in §2 only requires decoding of the original pair.

## 2. A translated square

Let $U,V,Z$ have arbitrary joint law of finite support in an abelian group. Assume $U-V$ determines the ordered pair $U,V$. Put
```math
G=H(U,V),\qquad r=I(U;V),\qquad \eta=I(U,V;Z).
```
We prove
```math
\boxed{4G+2H(Z)\le6H(U+V+Z)+10r+13\eta.}\qquad\text{(T1)}
```

Duplicate $U$ given $V,Z$, then duplicate $V$ given both copies of $U$ and $Z$. Call the first part $a,b$, the second $d,e$ and the translation $c$. Each cross pair together with $c$ has the original law. Each difference between opposite parts recovers its two entries. The law is symmetric within each part. In particular the second duplication preserves the first symmetry because its conditional distribution is symmetric in the two entries of the first part.

Write $[a,bd]$ for the mean of the entropy of $(a,b+d)$ in the two orientations of the square. The second orientation interchanges $a,d$ and $b,e$, leaving $c$ fixed. Juxtaposition within a word means addition. A comma separates observations. Brackets are invariant under $a\leftrightarrow b$, $d\leftrightarrow e$, and the simultaneous exchange of parts. Reversing the orientation only negates the decoding difference.

Put
```math
\begin{aligned}
h&=[a],& z&=[c],& B&=[acd],& M&=[a,c],& T&=[ac],\\ F&=[abc],& Q&=[abcd],& P&=[a,b,cd],& R&=[b,d,ac].
\end{aligned}
```
Write $H_3=[a,c,d]$, $H_4=[a,b,c,d]$, $H_5=[a,b,c,d,e]$. Then $2h=G+r$, $H_3=G+z-\eta$, and $B=H(U+V+Z)$. By §1 each duplication at most doubles the total correlation conditional on $c$. Consequently
```math
H_5-z\ge4(M-z)-4\big(2M-H_3-z\big)=4H_3-4M .\qquad\text{(T2)}
```

We use the common-function inequality throughout. Whenever two lists each give a third list and jointly give a fourth, the entropies of the first two add to at least those of the last two. Here are all the estimates needed.

* $M\le h+z$ and $2T\ge H_3$. For the second, $ac,cd$ recover $a,d$ from their difference, then $c$.
* $G+H_5\le2R\le2F+2B$. The lists $a,d,bc$ and $a,d,ce$ each have entropy $R$ after relabeling. Both give $a,d$, and subtracting $bc,ce$ recovers $b,e$, then $c$. Also the words $abc,acd$ recover $b,d$ by subtraction and then $ac$.
* $Q+P\le2h+2B$. The lists $a,bcd$ and $b,acd$ both give $abcd$ and together give $a,b,cd$. Each of these two entropies is at most $h+B$. For example $[a,bcd]$ is the mean of $H(a,bcd)\le H(U)+B$ and, in the other orientation, $H(d,ace)\le H(V)+B$, while $2h=H(U)+H(V)$.
* $H_4+T\le P+M$. The lists $a,c$ and $ac,de$ share $ac$ and give $a,c,de$ together. The lists $a,b,cd$ and $ab,c,d$ share $ab,cd$ and give all four entries together. Hence
```math
T+[a,c,de]\le M+[ac,de],\qquad
[ab,cd]+H_4\le P+[ab,c,d].
```
The two intermediate terms on each side cancel by exchange of parts.
* $H_5+F\le h+Q+H_4$. The required chain is
```math
\begin{aligned}
[abc,d]&=[a,cde]\le h+Q,\\ F+[abc,d,ce]&\le[abc,d]+[abc,ce],\\ [ac,cde]+H_5&\le[b,ac,cde]+[a,c,d,e].
\end{aligned}
```
For the first line $a,acde$ gives $a,cde$. In the second line the common observation is $abc$. In the third line both lists give $ac,cde$ and together give all five entries. Use $[abc,d,ce]=[b,ac,cde]$, $[abc,ce]=[ac,cde]$ and $[a,c,d,e]=H_4$.

Combining the last three estimates,
```math
H_5+F\le h+Q+P+M-T\le3h+2B+M-T .
```
Twice this inequality and $G+H_5\le2F+2B$, together with $H_3\le2T$, give
```math
G+3H_5+H_3\le6h+6B+2M .
```
By (T2) and $M\le h+z$,
```math
G+13H_3+3z\le6h+6B+14M\le20h+6B+14z .
```
Substitute $H_3=G+z-\eta$ and $2h=G+r$ to obtain (T1).

## 3. A collision and a final common neighbor

Take $(c,d)$ uniform on $\Gamma$. The letters from §2 are local to the square calculation. Write
```math
u=1-H(c),\qquad v=1-H(d),\qquad i=I(c;d),\qquad u+v+i=\sigma .
```

* Duplicate $c$ given $d$, calling the copy $z$.
* Duplicate $(c,d)$ given $z,c+d$, calling the copy $(b,e)$.
* Draw $a$ according to the law of $d$ given $c,z$, independently of $b,d,e$ given $c,z$.

Write $Q=(b,c,d,e)$ and $T=(Q,a,z)$. By construction
```math
b+e=c+d,\qquad
(b,e),(c,d),(c,a),(z,d),(z,e),(z,a)\in\Gamma .\qquad\text{(S1)}
```
Each listed pair has the uniform edge law. One can exchange $(c,d)$ and $(b,e)$ in the law of $Q,z$. We never apply this exchange with $a$ present. In particular there is no requirement that $(b,a)$ be an edge.

Put $\Delta=I(c;z)$. Since $c,z$ are independent draws given $d$, the triples $c,z,d$ and $c,z,a$ have entropy $2g-H(d)$ and the same law. It follows that
```math
\begin{aligned}
\chi&=H(a\mid Q,z)=H(a\mid c,z)=H(d\mid c,z)=1-v-2i+\Delta,\\ \xi&=H(z\mid a,c)=H(z\mid e)=1-u-i .
\end{aligned}
```
Indeed subtract $2H(c)-\Delta$ from $2g-H(d)$ for the first line. The second uses conditional independence of $c,z$ given $a$, and the edge law of $z,e$.

Write $T_0=H(Q,z)$. The second copy and the last draw yield
```math
\begin{aligned}
T_0&=2H(c,z,d)-H(z,c+d)\ge4g-2H(d)-H(z)-s,\\ H(T)&=T_0+\chi\ge3g-3i-s+\Delta,\\ \kappa&=3+s-H(T)\le2\sigma+3i+\theta-\Delta\le5\sigma+\theta .
\end{aligned}\qquad\text{(S2)}
```
Define
```math
p=b-c=d-e,\qquad r=b-d=c-e .
```
Then $p+r=b-e,\ r-p=c-d$. Both differences decode by (S1), so $p,r$ determine $Q$. No division by two is involved.

The estimate needed from the collision is
```math
\boxed{E=H(z,c,e)\ge3-14\sigma-4\theta .}\qquad\text{(S3)}
```

### The upper estimate

Write $t=H(c,e)=H(b,d)$, $M=H(a,b,c)+H(z,d,e)$. Let $P=a+p,\ R=z+p$. The pair $P,b$ gives $a-c$ and therefore $a,c$. Likewise $R,d$ gives $z-e$ and therefore $z,e$. Thus
```math
H(P)+H(R)\ge M-2 .
```
Each of $P+c,P+e,R+c,R+e$ is a sum in $A+A$, respectively $a+b,a+d,z+b,z+d$. Here we use sums within each side as well as across the graph. The list $c,e,P,R$ determines $T$, since $R-P=z-a$ gives $z,a$, then $p,b,d$ follow. The common-function rule gives
```math
\begin{aligned}
H(T)+t
&\le H(c,e,P)+H(c,e,R)\\ &\le H(c,P)+H(e,P)+H(c,R)+H(e,R)-H(P)-H(R)\\ &\le6+4s-M .
\end{aligned}\qquad\text{(S4)}
```

### The lower estimate

The lists $c,e,z$ and $b,d,z$ have equal entropy $E$ by the exchange in $Q,z$. Both give $z,r$ and together they give $Q,z$. Since $p,r$ determine $Q$,
```math
H(p\mid z)\ge H(p\mid r,z)=T_0-H(z,r)\ge2T_0-2E .\qquad\text{(S5)}
```
Now $a,b,c,z$ and $z,d,e$ both give $z,p$ and jointly give $T$. Hence
```math
H(T)+H(z,p)\le H(a,b,c,z)+H(z,d,e)\le M+\xi .
```
Using $H(z)-\xi=i$ and (S5) gives
```math
M+2E\ge3H(T)-2\chi+i .
```
Comparing with (S4) gives $2E-t\ge6-4\kappa-2\chi+i$. Also $E-t=H(z\mid c,e)\le H(z\mid e)=\xi$. Thus
```math
\begin{aligned}
E&\ge6-4\kappa-2\chi-\xi+i\\ &=3-4\kappa+2v+u+6i-2\Delta\\ &\ge3-8\sigma-6i-4\theta+2\Delta+2v+u\\ &\ge3-14\sigma-4\theta .
\end{aligned}
```
This proves (S3).

## 4. A translation of a sum

Let
```math
J=z+r,\qquad B=c+a,\qquad B+p=b+a,\qquad \eta=I(B;p).
```
Here $c,a$ have the uniform edge law. We only need $b+a$ to be a sum of two elements of $A$. We claim
```math
\boxed{\eta\le18\sigma+6\theta,\qquad
H(p)\ge1+2\eta-15\sigma-5\theta .}\qquad\text{(S6)}
```
First $B,J,d,e$ determine $T$, since $J+e-B=z-a$ gives $z,a$, then $c=B-a$ and $b=c+p$. The identities $J+d=z+b$ and $J+e=z+c$ give $H(J,d),H(J,e)\le1+s$. Also $J-b=z-d$ determines $z,d$, so $H(J,b)=E$ and $H(J)\ge E-1$. Since $d,e$ determine $p$,
```math
\begin{aligned}
\eta&\le I(B;J,d,e)
\le s+H(J,d)+H(J,e)-H(J)-H(T)\\ &\le2s+\kappa-E\le18\sigma+6\theta .
\end{aligned}\qquad\text{(S7)}
```
The last step uses (S2), (S3) and $2s=3+\theta-\sigma$.

On the other hand (S5) gives $H(p)\ge2H(T)-2\chi-2E$. Use $E\le2s+\kappa-\eta$ from (S7) and then (S2). We obtain
```math
\begin{aligned}
H(p)&\ge4-2s-4\kappa+2\eta+2v+4i-2\Delta\\ &\ge1+2\eta-7\sigma-8i-5\theta+2v+2\Delta\\ &\ge1+2\eta-15\sigma-5\theta .
\end{aligned}
```
This proves (S6).

## 5. Use only the information carried by the sum

Given $B$, draw $(U,V)$ from the conditional law of $(c,a)$ given $c+a=B$, independently of $p$. The unconditional pair is again uniform on $\Gamma$. Its difference decodes, $U+V=B$, and
```math
I(U,V;p)=I(B;p)+I(U,V;p\mid B)=\eta .
```
The original pair $c,a$ might contain more information about $p$ than its sum does. Resampling eliminates this extra cost.

Use (T1) with $Z=p$. Since $B+p=b+a\in A+A$ on the original probability space,
```math
4g+2H(p)\le6s+10i+13\eta .
```
Insert the lower estimate of (S6), $g=2-\sigma$, $i\le\sigma$ and $2s=3+\theta-\sigma$. Then use its upper estimate. This gives
```math
1\le41\sigma+13\theta+9\eta\le203\sigma+67\theta .
```
Consequently
```math
2s\le608\sigma+202\theta\le608(4s-3g).
```
Rearrangement proves $D\le S^{4/3-1/912}$.

## Edits for this page

* The mathematics is written for GitHub. The title and one heading are reworded, and the status labels of the original file are left out.
* Links to working files that are not published here are removed, together with the closing section on tests and sources. So is one sentence giving the probability of the outcome in the example, which was not checked independently.
* Two sentences from the independent check are added: the precise form of the common-function rule in Section 1, and why each entropy in the estimate $Q+P\le2h+2B$ of Section 2 is at most $h+B$.
