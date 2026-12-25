# Part VI. Two special readings of the same mixed sum

[Overview](../PROOF.md) · [Part V](part-5.md) · [Part VII](part-7.md)

## 1. What this part adds

This part proves one more instruction, **double**, which gives a new comparison (R2) of [Part V](part-5.md). It uses the old low-cost point on **each** of two lines meeting at a different point. Two pairs of observations then have small joint entropy. They determine the same mixed quantity. Their two conditional costs can be compared jointly using the midpoint as a third position. To control dependence we choose several successive minima in a finite calculation. Replacing the next minimum by the preceding one for free would leave a gap. The inputs are Parts I to V and the weighted inequality (W2) of [Part VII](part-7.md), §2, whose proof does not depend on the other parts.

Katz and Tao introduced the corner. The use of conditional laws draws on Cinna Davis and collaborators. Yu Masumoto supplied the three rows, fourth line, redraw through a single value, finite induction and multiple-sample method. The coupling behind the weighted inequality is **Rahim Iqbal's**.

## 2. Three-projection input

If the difference of two observations $X,Y$ recovers both of them given the common condition, then by (W2)
```math
12 H(X,Y)\le9H(X)+9H(Y)+4H(X+Y).\qquad\text{(D2)}
```
All entropies use the same common condition, which can include a mixed observation.

## 3. A bound for two readings, one at the mark

Use a graph $(A,D)$, with $D$ recovering A, and $P_t=A+tD$. Write
```math
H=H(D),\qquad H(P_t)\le M,\qquad H(P_0)\le B\le M,\quad d=M-B.
```
Use averaged entropies under any given common finite condition. Call an allowed nonzero position an ordinary time in this part. Height ranges and exceptions are in §7. Take the three earlier results required for a **double** instruction to be
```math
\mathbf D=(a,f),\qquad\mathbf Z=(z_1,z_2,z_b),\qquad
\widetilde{\mathbf D}=(l,c_0).
```
They assert (R2), (S1), (R2), respectively. The two integers $n,k$ in the instruction give the signed sample rows $(K_n,F_n),(K_k,F_k)$ from (N1), or (N7) for 6 or 16. In particular $F_j\gt K_j+1$.

Let $\bar w$ and $\bar c$ be distinct ordinary times. Draw lines 1 and 2 independently over their shared point at $\bar w$. We first prove
```math
H(P_{\bar c,1},P_{0,2})\le M+B-q,\qquad\text{(D3)}
```
where the following expressions are determined entirely by the input prices,
```math
\begin{split}
U&=z_1M-z_2H-z_b d,\qquad J_0=3H-2M+d,\\ Y_*&=(M+U-aJ_0-fd)/(1-a),\\ q&=\frac{F_n(H-Y_*)-H+M}{F_n-K_n}.
\end{split}\qquad\text{(D4)}
```
A negative q remains a valid bound.

To verify this, draw a third line from the graph through $P_{0,2}$ only, independently of everything else given that value. Put $C=P_{\bar c,1}$ and $N=D_3$. Then $H(N)=H$, and
```math
x=I(C;N)=I(C;P_{0,2})
```
since N recovers the shared point and its draw is conditionally independent of C through that point. For every multiplier $\xi\ne0$ required in this paragraph,
```math
H(C+\xi N)\le Y_* .\qquad\text{(D5)}
```
Indeed the three lines cost $3H-H(P_{\bar w})-H(P_0)\ge J_0$ jointly. Under $C+\xi N$, line 1 still determines the corner from its direction. Use (R8) with $\bar c,\bar w$ and the coefficient of $D_3$ multiplied by $\xi$. The earlier Z bound with $\rho=0$ gives U for the second summand after removing its scalar coefficient. At time zero the first summand has cap B. Thus (R9) holds with these prices for **each** such multiplier, and solving it gives (D5). This part uses no special selection of $\bar c$.

Write $s=M-H(C)\ge0$. Use the signed sample row on $(C,N)$, with count n. For some $\xi$ the lower bound is
```math
H(C+\xi N)\ge H-x+(K_n x-H+M-s)/F_n.
```
This follows from $H(N\mid C)=H-x$ and the sample bound for the information about C in $N+C/\xi$. Comparing with (D5) gives
```math
F_n(H-Y_*)-H+M\le (F_n-K_n)x+s\le(F_n-K_n)(x+s).
```
Thus $x+s\ge q$, proving (D3). The slack s matters here because substituting M for $H(C)$ in the lower bound without charging s can increase the proposed lower bound. The same (D3) holds on exchanging the two lines.

## 4. A new meeting and two uses of the mark

At stage $i$, among the finite triples $(w;c,b)$ in §7 choose one minimizing
```math
\rho_i=2M-H(P_{c1},P_{b2}),
```
where 1 and 2 are independently drawn through the ordinary point at w. Both c and b are ordinary and different from w. They may equal each other. In particular $0\le\rho_i\le2M$. For the chosen triple draw 3 through $P_{b2}$ alone, with fresh randomness. Consider the pair 2,3 and a permitted nonzero multiplier $\lambda$. Set
```math
Z=P_{w2}+\lambda D_3,\quad z=H(Z),\quad
t(g)=\frac{w(g-b)-\lambda b}{g-b-\lambda}.
```
Writing $P_{tj}$ for the point at t on line j, formula (3) expresses Z using $P_{t(g),2},P_{g3}$. Its two coefficients are nonzero for the uses below. Put
```math
g_*=\frac{b(w+\lambda)}w,\qquad
t_*=\frac{b(w+\lambda)}{b+\lambda}.
```
The pairs of times $(t,g)$ of interest are
```math
(0,g_*),\quad (t_*,0),\quad (t(g_*/2),g_*/2).\qquad\text{(D6)}
```
All the indicated times except the displayed zeros are ordinary. Each of the first two pairs has joint price at most $M+B-q$ by (D3) with meeting b. The third pair has price at most $2M-\rho_{i+1}$ because its positions are available in the **next** minimum. The marginal of lines 2 and 3 is the law used by that minimum. Thus after giving Z,
```math
\begin{split}
H(P_{03}\mid Z),\ H(P_{g_*,3}\mid Z)&\le M+B-q-z,\\ H(P_{g_*/2,3}\mid Z)&\le 2M-\rho_{i+1}-z .
\end{split}
```
These are bounds on the **same** line 3 under the **same** condition. We have not taken the two conditional points to be independent.

Their difference is $g_{\ast} D_3$, which recovers line 3. With Z this also recovers line 2 from its times w and b. The joint price of the two conditional points is exactly
```math
2H-H(P_b)-z\ \ge\ 2H-M-z .
```
Their sum is twice the midpoint. Subadditivity and then (D2) therefore give
```math
\begin{split}
2H-M-z&\le 2(M+B-q-z),\\ 12(2H-M-z)&\le18(M+B-q-z)+4(2M-\rho_{i+1}-z).
\end{split}
```
Equivalently, writing
```math
A_0=3M+2B-2H-2q,\qquad
A_1=\frac{38M+18B-24H-18q}{10},\qquad u=\frac25 ,
```
we have the uniform bound
```math
z\le\min(A_0,A_1-u\rho_{i+1}).\qquad\text{(D7)}
```
The first term needs only the first two pairs in (D6).

## 5. Lower comparison for the selected triple

Use the same three-line law as §4. Write $C=P_{c1}$ and $N=D_3$. Then
```math
x=I(C;N)=I(C;P_{b2}),\qquad \rho_i\ge x+M-H(C).
```
Apply the signed sample comparison with count k to $(C,T N)$ where the positive integer T will be fixed in §7. Thus for some nonzero $\eta$, putting $l_1=T/\eta$ and $y=H(L)$ with $L=C+l_1N$, we have
```math
y\ge H-x+(K_k x-H+H(C))/F_k
\ge H-(1-K_k/F_k)\rho_i-(H-M)/F_k .\qquad\text{(D8)}
```
The multiplier T does not change $H(N)$ or $I(C;N)$. As in §3 the second inequality uses $F_k-K_k\ge1$.

The full three-line price is $3H-H(P_w)-H(P_b)\ge3H-2M$. Indeed, given 2 the extra costs are $H-H(P_w)$ and $H-H(P_b)$ and the two draws are independent given 2. Knowing $L,D_1$ gives $P_{c1}$ and hence $D_3$, so the line at each end is recovered and the two middle readings recover line 2. For each required r outside $w,c$ use
```math
L=\frac{c-w}{r-w}P_{r1}+\frac{r-c}{r-w}Z,\qquad
\lambda=l_1\frac{r-w}{r-c}.\qquad\text{(D9)}
```
The bound $z\le Z_{\rm up}$ from (D7) is uniform over this list after the exclusions in §7. Conditional on L the direction entropy on line 1 is at least $3H-2M-y$. The ordinary cap is $M+Z_{\rm up}-y$ and the cap at zero is $B+Z_{\rm up}-y$. This time zero is a **separate** observation from w and c. Equation (D9) is valid there by the scale choice. Applying $\widetilde{\mathbf D}=(l,c_0)$ gives
```math
M+Z_{\rm up}-y\ge l(3H-2M-y)+c_0 d .
```
Combining this with (D8) gives, with
```math
T_0=(1+2l)(H-M)+c_0 d-(1-l)(H-M)/F_k,\qquad
v=(1-l)(1-K_k/F_k),
```
the two inequalities
```math
T_0\le A_0+v\rho_i,\qquad T_0\le A_1+v\rho_i-u\rho_{i+1}.\qquad\text{(D10)}
```
The choices of $C,N,T,\eta$ at different i need not agree. The coefficients, prices $H,M,B$ and hence $T_0,A_0,A_1,u,v$ are the same.

## 6. Paying for the finite sequence

Use $N_0=1400$ and $\theta=v/u$. Exact arithmetic verifies $0\lt v\lt 1$ and $0\lt \theta\le49/50$ at every application. Take the second inequality of (D10) at $0\le i\lt N_0$ with weights $(1-\theta)\theta^{N_0-i}$, and the first at $i=N_0$ with weight $1-\theta$. Finally use $T_0\le A_1+v\rho_0$ from the second at zero with weight $\theta^{N_0+1}$. These weights add to one. Each $\rho_i$ for $1\le i\le N_0$ cancels since $u\theta=v$. The remaining cost is $v\theta^{N_0}\rho_0\le2(49/50)^{N_0}M$. We obtain
```math
T_0\le (1-\theta)A_0+\theta A_1+2(49/50)^{1400}M .\qquad\text{(D11)}
```
The last first-bound use only needs (D3), so no $\rho_{N_0+1}$ term is required. Allowing that extra family of triples in §7 is harmless.

The instruction **double** substitutes (D4) into (D11), writes $B=M-d$ and solves for M. The output is $M\ge a'H+f'd$. Both coefficients are rounded down at scale $10^{30}$. Both output coefficients lie strictly between zero and one. The retained finite error is essential even though it has very little numerical impact.

## 7. A single finite list and every omitted time

Use depth $0\le j\le16$, height $P_j=2^{2^{256+8192j}}$ and exception allowance $J_j=2^{104-5j}$. At depth zero use the results of step 12 of Part II, as in Part V. At each new instruction put $P=P_{j-1}$, $s=J_j$. A previous result at P allows $32s$ omissions and the input graph now has its cap through $P^{2^{8192}}$ with at most s omissions. Earlier instructions continue to work because this new height exceeds $P^{1024}$. In (S1) increasing the required height increases the assumed range of the pair bounds. The mark at zero always has its own cap. The lower limit of s is $2^{24}$. The earlier signed sample comparisons use multipliers of height at most P.

Use heights $F^{(i)}=P^{32^i}$ for $0\le i\le1401$, distinct from the numerical sample coefficients $F_k$. At index i the minimum is over all triples of the stated kind of height at most $F^{(i)}$, omitting zero and the original exceptions. These choices exist since there are more than $s+3$ integers even in the smallest range. They are made on the averaged entropies before the choice of scale.

**First use of the mark.** For (D3) take $\bar w,\bar c$ through $F=F^{(1401)}$. The reciprocal sample multiplier $\xi$ in (D5) costs at most P. For ordinary r through P, as well as zero, the required parameter $\xi(r-\bar w)/(r-\bar c)$ has height at most $4P^3F^2\le F^6$ outside $\bar w,\bar c$. Thus (S1) at the old depth with $K=F^6$ and zero saving requires at most $PF^{18}$, which fits since $1+18\cdot32^{1401}\lt 2^{8192}$. Reinstate zero as an allowed point on that call. The old D comparison under the sum uses at most $s+2$ omissions. The sample estimates are applied to the variable itself and require no further allowed times from this graph.

**Avoid the poles and keep zero.** For the chosen $(w;c,b)$ in the second use, exclude as values of $\lambda$
```math
0,\ -w,\ -b,\ w,\quad\text{and the root of }
\lambda(2w-b)=-bw
```
when there is such a root. These exclusions ensure that $g_{\ast},t_{\ast}$ are finite and nonzero, and that $g_{\ast}/2$ differs from $b,b+\lambda$. For clarity, $g_{\ast}=b$ and $t_{\ast}=b$ are impossible because $\lambda\ne0$ and $w\ne b$. Also $g_{\ast}=b+\lambda$ is impossible. The midpoint's solved t is nonzero and differs from b and w. In addition exclude the preimages of the original exceptional set under
```math
\lambda\longmapsto g_*,\quad t_*,\quad g_*/2,\quad
t(g_*/2)=\frac{bw(w+\lambda)}{bw+\lambda(2w-b)} .
```
Each is an injective affine or fractional linear function off its poles since $bw(w-b)\ne0$. At most $4s+10$ multiplier values are excluded in total.

At $r=0$ the needed multiplier is $Tw/(c\eta)$. For every possible nonzero $\eta$ of height at most P each excluded multiplier forbids at most one integer T. The list of $\eta$ has at most $3P^2$ members. Thus among the first $P^4$ positive integers there is an admissible T, because $3P^2(4s+10)\lt P^4$. Choose it **before** the signed sample comparison. For whichever $\eta$ results, $l_1=T/\eta$ costs at most $P^5$ in height and $r=0$ is safe. For all other r in (D9) the map to $\lambda$ is again injective off its pole. Including $w,c$ and the old omissions costs at most $5s+12\le32s$ positions. The ordinary comparison under L can omit these, and its marked observation is available.

**Next minimum.** Put $F=F^{(i)}$ at the current stage. For r up to P the multiplier in (D9) has height at most $4P^7F^2\le F^{10}$. For $g_{\ast},t_{\ast}$ the height bounds $2F^2 F^{10},4F^3 F^{20}$ suffice. The midpoint has height at most $F^{14}$, and the bound in (3) gives height at most $3 F^2 F^{10} F^{14}\le F^{28}$ for its partner. They are all available through $F^{32}=F^{(i+1)}$. This verifies the calls in (D6), including the use of (D3), and explains why using $\rho_i$ for the midpoint without enlargement would have been unjustified. The argument does not require the separate finite lists to be closed under unrestricted iteration of the fractional linear transformations.
