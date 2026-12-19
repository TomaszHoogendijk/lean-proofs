# Two servers per projective point suffice

Let $q=p^e>2$ be a prime power, let $s\ge 1$, and put

$$
V=\mathbb F_q^s,\qquad N=1+q+\cdots+q^{s-1},\qquad m=N+1.
$$

**Theorem.** Choose any two nonzero vectors on every one-dimensional subspace of $V$, using a separate server for each choice. Every list of $m$ nonzero requests, with repetitions allowed, has pairwise disjoint recovery sets. Each set is a singleton on the requested point or a pair on distinct other points whose span contains the request. Consequently

$$
\operatorname{FB}(s,N+1,q)=2N.
$$

This answers the remaining case of [Kılıç, Ravagnani and Salizzoni, Open Problem 3.13](https://arxiv.org/pdf/2508.02586v2#page=10) identified by [Barouch Essayag and Lev Zabokritskiy (Yohananov), §5](https://arxiv.org/pdf/2611.34382v1#page=17). The second paper supplies the determinant method. The change is to count all $m$ factors together.

## Short proof using the paper

Write $(a)_j=a(a-1)\cdots(a-j+1)$, with $(a)_0=1$. The key observation is

$$
v_p((m)_j)<ej \qquad (1\le j\le m).
$$

Indeed $m\equiv 2\pmod q$, so $q\nmid m$ and $v_p(m)<e$. This settles $j=1$. For $j>1$ use $(m)_j=m(N)_{j-1}$ and [Lemma 3.5](https://arxiv.org/pdf/2611.34382v1), whose proof works for every prime. In particular if $p=2$ and $e\ge2$, the extra factor has valuation exactly one.

Let $X=\sum_L x_L$ over projective points and $X_H=\sum_{L\subseteq H}x_L$ for a hyperplane $H$. Lemma 3.3 gives the quotient determinant up to a nonzero constant as

$$
X\prod_H (X-qX_H).
$$

The determinant identity and the extraction of recovery sets in Lemma 3.1 are characteristic-independent. Fix multiplicities $c_L$ of sum $m$. Normalize the coefficient of $\prod_L x_L^{c_L}$ by $m!/\prod_L c_L!$. Choosing $X$ everywhere contributes $1$. Choose $-qX_H$ from $j\ge1$ factors, and fix one summand from each of those $X_H$. If $b_L$ records the resulting multiplicities, the normalized contribution vanishes unless $b_L\le c_L$ for all $L$. Otherwise it equals

$$
(-q)^j\frac{\prod_L(c_L)_{b_L}}{(m)_j}.
$$

Every such contribution has strictly positive $p$-adic valuation. The normalized coefficient therefore belongs to $1+p\mathbb Z_{(p)}$ and cannot vanish. Lemma 3.1 now gives serving, and Lemma 2.5 gives the matching lower bound. If a pair uses the same projective point twice, one server on that point suffices.

## Self-contained proof following the Lean formalization

The following argument works over the integers and labels the $m$ requests separately, including equal ones. It proves all the ingredients used above.

### The valuation estimate

Let $N_d=\sum_{i=0}^{d-1}q^i$. We show $v_p((N_d)_j)<ej$ for $1\le j\le N_d$ by induction from $N_0=0$. Consider the first $j$ terms descending from $N_{d+1}=qN_d+1$. The multiples of $q$ among them are

$$
qN_d,\ q(N_d-1),\ \ldots,\ q(N_d-b+1)
$$

for some $0\le b\le N_d$. Each has its own preceding term congruent to $1$ modulo $q$, of valuation zero. If $b>0$ these $2b$ terms have total valuation $eb+v_p((N_d)_b)<2eb$. Every remaining term has valuation less than $e$. This also proves the estimate when $b=0$. The step from $N_s$ to $m=N_s+1$ is the observation above. The Lean proof groups the same multiples via Legendre's recursion for factorials.

### A permanent that cannot vanish

Let $L$ be an $m\times m$ integer matrix with $L_{ij}=1+qA_{ij}$. Expand its permanent

$$
\operatorname{per} L=\sum_{\sigma}\prod_i L_{i,\sigma(i)}.
$$

Choosing $1$ in every row contributes $m!$. Fix a nonempty set of $j$ rows where the $qA$ term is chosen. After fixing the images of those rows under an injection, each of the $(m-j)!$ completions gives the same product. The total for these rows is divisible by $q^j(m-j)!$. But

$$
v_p(q^j(m-j)!)=ej+v_p((m-j)!)>v_p(m!).
$$

Hence $\operatorname{per}L\equiv m!\pmod{p^{v_p(m!)+1}}$, in particular it is nonzero.

### The orbit matrices

Use the $m$ scalar orbits $\mathcal O$ on $V$, including the orbit of zero. Write $[x]$ for an orbit and choose a representative $u_I$ for each orbit $I$. Define the following integer matrices and function, where $\mathbf 1$ denotes an indicator.

$$
T_r(I,J)=-\#\{a\in\mathbb F_q^\times:[u_I+ar]=J\},\qquad
w(z)=1-q\mathbf 1_{z=0},\qquad C(I,H)=w(u_H\cdot u_I).
$$

For $b,d\in\mathbb F_q$ we have

$$
-\sum_{a\ne0} w(b+ad)=w(b)w(d).
$$

For $d=0$ the summand is constant. Otherwise $a\mapsto b+ad$ permutes the field and the sum of $w$ over the whole field is zero. Since $w$ is unchanged by nonzero scaling, the identity gives

$$
T_r C=C\,\operatorname{diag}\big(w(u_H\cdot r)\big)_{H\in\mathcal O}.
$$

Every column of $C$ is nonzero since its entry at the zero orbit is $1-q$. Distinct columns have distinct joint eigenvalue lists. Indeed, equal lists would give two linear forms $u_H\cdot(-)$ with the same kernel. The zero form is distinguished by its full kernel, and two nonzero forms with the same kernel are proportional. That would give identical orbits.

For completeness, in a nontrivial dependence over $\mathbb Q$ with minimal support, choose two participating columns $H,H'$ and an $r$ distinguishing them. Applying $T_r-w(u_{H'}\cdot r)\mathrm{Id}$ eliminates $H'$ and preserves a nonzero coefficient at $H$, a contradiction. Thus $\det C\ne0$.

### Using each label exactly once

For requests $r_1,\ldots,r_m$ put $L_{Hj}=w(u_H\cdot r_j)$. The preceding identity gives

$$
\det\left(\sum_j z_j T_{r_j}\right)
=\prod_H\left(\sum_j L_{Hj}z_j\right).
$$

The coefficient of $z_1\cdots z_m$ on the right is $\operatorname{per} L\ne0$. Lean extracts this coefficient by inclusion-exclusion. For each set $S$ of omitted labels evaluate with $z_j=0$ on $S$ and $1$ elsewhere and sum with sign $(-1)^{|S|}$. Every term missing a label cancels. A term of degree $m$ using every label uses each once.

Expanding the determinant on the left therefore gives bijections $j\mapsto I_j$ and $j\mapsto J_j$ onto the orbits such that $T_{r_j}(I_j,J_j)\ne0$ for all $j$. For some $a_j,b_j\ne0$,

$$
u_{I_j}+a_j r_j=b_j u_{J_j}.
$$

Use the first server on $I_j$ and the second server on $J_j$, dropping the zero orbit. Rescaling representatives changes only the coefficients. Both orbits cannot be zero since $r_j\ne0$. If one point equals the requested point, keep that server alone. This includes the case of two equal nonzero orbits. Otherwise the two points are distinct and both coefficients are nonzero. Bijections and the separation of the two server copies give disjointness.

### Minimum length

In any matrix of length $n$, let $n_P$ count nonzero columns on $P$. For $t$ copies of a request on $P$, at most $n_P$ disjoint recovery sets can be singletons. All others need at least two columns. Thus $2t\le n+n_P$. Summing over the $N$ points gives $2tN\le n(N+1)$, even with zero or repeated columns. For $t=N+1$ this gives $n\ge2N$, attained by the construction. At equality every $n_P\ge2$, so every $n_P=2$ and no column is zero. $\square$
