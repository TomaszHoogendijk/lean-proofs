# A second proof via tridiagonal elimination

This proof gives an exact rational algorithm and, in particular, the upper bound. The [direct proof](README.md#direct-proof) is shorter. Indices in this note start at 1. The Lean files start at 0.

## 1. From a graph to its signature

Let $G$ be a connected threshold graph on $n\ge2$ vertices. Write its creation sequence as

$$0^{t_1}1^{s_1}\cdots 0^{t_h}1^{s_h}.$$

There are $h\ge1$ levels, with **every** $t_i,s_i\ge1$. In particular $t_1=1$ is allowed. Write $m=2h$, and let $b=(t_1,s_1,\ldots,t_h,s_h)$ be the cell sizes. Let $a$ be $b$ with its first and last entries each decreased by two. Thus $a_1,a_m\ge-1$, all interior entries are at least 1, and $\sum a_j=n-4$. At one level the diagonal is $(t_1-2,s_1-2)$.

[Runs.lean](ThresholdDistance/Runs.lean) obtains these cells by counting bit changes. [Signature.lean](ThresholdDistance/Signature.lean) defines the graph of any signature and the real symmetric tridiagonal $S_0$ with diagonal $a$ and off-diagonal $\sqrt 2$.

## 2. Why the index shifts by $h-1$

Here is the proof of the positive-index part of [Schmidt and Tura, (6.4)](https://arxiv.org/html/2612.02794#S6.E4) used in this project. For a vertex $v$ let $j(v)$ denote its cell. Set $c_i=2$ on odd cells and $c_i=1$ on even cells, and $c_{m+1}=0$. Put

$$\sigma_i=c_i-c_{i+1},\qquad P_i=\sum_{j(v)\le i}x_v,\qquad \Delta z_i=z_i-z_{i+1},\qquad z_{m+1}=0.$$

Each $\sigma_i$ is $1$ or $-1$. Exactly $h-1$ of them are negative. For distinct vertices the distance is $c_{\max(j(u),j(v))}$. Telescoping the signs and removing the diagonal yields

$$x^T D x=\sum_i\sigma_i P_i^2-\sum_v c_{j(v)}x_v^2.$$

Consider the auxiliary form

$$F(x,z)=-\sum_v c_{j(v)}x_v^2 + 2\sum_v x_v z_{j(v)} - \sum_i\sigma_i(\Delta z_i)^2.$$

Since $\sum_v x_v z_{j(v)}=\sum_i P_i\Delta z_i$, completing squares gives

$$F(x,z)=x^T D x-\sum_i\sigma_i(\Delta z_i-\sigma_i P_i)^2.$$

Differences are inverted by suffix sums. Thus $F$ has $i_+(D)+h-1$ positive directions. Completing squares in the vertex coordinates instead gives

$$F(x,z)=-\sum_v c_{j(v)}\left(x_v-\frac{z_{j(v)}}{c_{j(v)}}\right)^2+Z(z),$$

$$Z(z)=\sum_i\frac{b_i}{c_i}z_i^2-\sum_i\sigma_i(\Delta z_i)^2.$$

The vertex squares contribute no positive directions. Set $`z_i=\theta_i\sqrt{c_i}\,u_i`$ with $\theta_1=1$ and $\theta_{i+1}=\sigma_i\theta_i$. The coefficient of $u_i^2$ is $b_i-c_i(\sigma_{i-1}+\sigma_i)$ with $\sigma_0=0$. This subtracts two at each endpoint and zero elsewhere. Each adjacent cross term has coefficient $2\sqrt 2$. Consequently $Z(z)=u^T S_0 u$, giving

$$i_+(D)+(h-1)=i_+(S_0).$$

[Differences.lean](ThresholdDistance/Differences.lean), [Dual.lean](ThresholdDistance/Dual.lean) and [Reduction.lean](ThresholdDistance/Reduction.lean) verify these identities. The count is justified by transporting both a positive parametrization and linear equations with nonpositive common kernel. The method allows singular forms throughout.

## 3. Exact pivots, including zero

Process $a$ from left to right with an incoming correction $\delta$, initially 0. Put $d=a_j-\delta$. For $d\ne0$ the identity

```math
d u^2+2\sqrt 2\,uv=d\left(u+\frac{\sqrt 2}{d}v\right)^2-\frac2d v^2
```

counts one positive direction if $d>0$ and sets the next correction to $2/d$.

A final zero pivot contributes nothing. At any earlier zero, take the next coordinate too. If $a_{j+1}$ is its diagonal and $w$ the coordinate after it (zero at the boundary), the terms involving the pair are

```math
2\sqrt2\,uv+a_{j+1}v^2+2\sqrt2\,vw=2\sqrt2\left(u+\frac{a_{j+1}}{2\sqrt2}v+w\right)v.
```

The pair has one positive and one negative direction. Count the positive direction at the second entry, then restart with $\delta=0$. This is an exact elimination, including the edge to $w$. [Elimination.lean](ThresholdDistance/Elimination.lean) and [Tridiagonal.lean](ThresholdDistance/Tridiagonal.lean) prove that the resulting count $P$ equals $i_+(S_0)$.

## 4. The potential inequality

The accounting in [Pivots.lean](ThresholdDistance/Pivots.lean) uses **strict** cutoffs. A positive pivot $d$ leaves credit $[d>1]+[d>2]$. Thus a pivot of 1 leaves zero and a pivot of 2 leaves one. A negative or zero pivot leaves four. A fresh start has two.

Write $C$ for incoming credit, $C'$ for outgoing credit, and $p$ for the current contribution to $P$. The second entry of a zero pair has $p=1$ and resets the credit to two. At the last entry discard the outgoing credit, setting $C'=0$. The key inequality is

$$C' + 6p \le C+a_j+3.$$

To check it, first take an interior entry or the first entry.

* If the pivot is positive and $\delta\ge0$, then $C\ge2-\lfloor\delta\rfloor$. Integrality gives $\lceil d\rceil=a_j-\lfloor\delta\rfloor$. Hence $C'\le\lceil d\rceil-1\le C+a_j-3$, as required for $p=1$.
* A positive pivot with $\delta<0$ and the second entry of a zero pair both have $C=4$, $C'\le2$, and $a_j\ge1$.
* A nonpositive pivot has $p=0$, $C'=4$. An interior entry gives $C+a_j+3\ge4$. For the first entry use $C=2$ and $a_1\ge-1$.

At the last entry, the same inequalities suffice when $a_m\ge1$. When $-1\le a_m\le0$, a positive contribution requires either a negative correction or the second entry of a zero pair. Both have $C=4$, so $C+a_m+3\ge6$. A zero contribution needs only $C+a_m+3\ge0$.

Sum over the list. The initial credit is two and the final credit is zero, so

$$6P\le\sum_j a_j+3m+2=n+6h-2.$$

Equivalently, writing $M=m-P$ gives $\sum_j(a_j-3)\ge-6M-2$. Substituting $P=i_+(D)+h-1$ gives $6i_+(D)\le n+4$. [Sharpness.lean](ThresholdDistance/Sharpness.lean) supplies equality examples for every order after taking the floor.
