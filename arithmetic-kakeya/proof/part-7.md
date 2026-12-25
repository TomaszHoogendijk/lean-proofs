# Part VII. A weighted midpoint and the final certificate

[Overview](../PROOF.md) · [Part VI](part-6.md)

## 1. Statement

Put $P_{\ast}=2^{2^{131328}}$. For each reduced rational $a/q$, $|a|\le P_{\ast}$ and $1\le q\le P_{\ast}$, use the integer direction
```math
\big((P_*+1)q+a,-P_*q-a\big).
```
For the corresponding list $R$ of slopes $1/(P_{\ast}+1+a/q)-1$, the claim is
```math
\mathrm{SD}(R;-1)
\ \le\ \frac{9001305207589498057524462501128}{5382642501344198509511937369747}
=1.672283679501586224249017453230\ldots\lt 1.672283680 .\qquad\text{(W1)}
```
The same fraction gives an arithmetic Kakeya exponent.

The seven-pair coupling in §2 and its exchange of the last two samples come directly from **Rahim Iqbal**. The other ingredients are credited in Parts I to VI.

## 2. A weighted inequality on three ordinary positions

Let $(a,b)$ have finite support with $a-b$ determining $(a,b)$. Set
```math
A=H(a),\quad B=H(b),\quad h=H(a,b),\quad S=H(a+b).
```
The assertion is
```math
12h\ \le\ 9(A+B)+4S .\qquad\text{(W2)}
```
This holds under an arbitrary finite common condition if recovery is relative to that condition. All the following laws and entropies may include it. For equal caps (W2) gives $11/6$, which is weaker than Iqbal's unweighted $122/67$. When $A+B$ is nearly h, the weights in (W2) are better for the application.

Use [Iqbal's conditional copies](https://github.com/abdulrahimiqbal/verified-world-records/blob/00d4e4acac99c86358b61959a5b7b0019b10a453/examples/c3b_katz_tao/PROOF.md). Draw c with the conditional law of b given a, independently of b given a. Draw d with the law of a given $(b,c)$, independently of a given $(b,c)$. Given $(a+b,c,d)$ alone, redraw the pair $(a,b)$ independently of the old pair conditional on this triple. Write its value as $(a+t,b-t)$. The share of the sum is what permits one common t. The full law is unchanged under
```math
(a,b,c,d,t)\longmapsto(a+t,b-t,c,d,-t).
```
Before the final draw, $(a,b)$ and $(a,c)$ have the original law, as do $(d,b),(d,c)$ by the second redraw. After the last draw $(a+t,b-t),(a+t,c),(d,b-t)$ also have the original pair law. These are all the pairs used below.

Let $F=H(a,b,c,d,t)$. The first two samplings give the exact prices
```math
H(a,b,c)=2h-A,\qquad
H(a,b,c,d)=4h-2A-H(b,c).
```
For the last draw one must subtract the full price of the shared triple. Consequently
```math
\begin{split}
F&=2H(a,b,c,d)-H(a+b,c,d)\\ &\ge 8h-4A-4B-S-h=7h-4(A+B)-S.\qquad\text{(W3)}
\end{split}
```
Here $H(b,c)\le2B$ and $H(a+b,c,d)\le S+h$ because $(c,d)$ in reverse order has the original pair law.

There are two ways to bound F above. First,
```math
\begin{split}
F&\le H(b,c,d,t)+H(a,c+t)-H(c+t),\\ H(a,c+t)&=H(a,a+c+t)\le A+S,\\ H(b,c,d,t)&\le B+H(d+t)+h-A .
\end{split}
```
The first line uses the overlap $c+t$ and union of the two indicated tuples. For the last line, from b and $d+t$ one knows $d-(b-t)$. This recovers $(d,b-t)$, hence t. The remaining c costs at most $H(c\mid d)=h-A$. Similarly
```math
\begin{split}
F&\le H(a,c,d,t)+H(b,d-t)-H(d-t),\\ H(b,d-t)&=H(b,b+d-t)\le B+S,\\ H(a,c,d,t)&\le A+H(c-t)+h-B .
\end{split}
```
Indeed a and $c-t$ give $(a+t)-c$, recovering $a+t,c$ and then t. The remaining d costs at most $H(d\mid c)=h-B$. By the full-law exchange $H(c+t)=H(c-t)$ and $H(d+t)=H(d-t)$. Adding the two estimates cancels these costs and gives
```math
2F\le A+B+2S+2h .
```
This and (W3) prove (W2). At no point do we require independence of the two endpoints, or independence of the final shift from the earlier samples.

**Example.** Use the uniform law on all twelve ordered unequal pairs drawn from $\lbrace0,1,4,10\rbrace$. The six positive differences are $1,3,4,6,9,10$, all distinct. Thus the difference recovers the ordered pair. One possible history has $a=0,b=1,c=4,d=10$. Redrawing through $(1,4,10)$ can give $(1,0)$ and $t=1$. From $a=0$ and $c-t=3$ we obtain difference $-3$, hence $(a+t,c)=(1,4)$. From $b=1$ and $d+t=11$ we get difference 10, hence $(d,b-t)=(10,0)$. These recoveries are used in separate upper bounds.

## 3. The certificate

The certificate [certificate-568.json](../scripts/certificate-568.json) is a list of 568 instructions. Six of them are the results of step 12 of Part II: **oldZ**, **oldJ**, **oldD**, **oldA**, **oldV** and the seed row **oldL**. The others are 70 × **obs**, 14 × **beta**, 43 × **renew0**, 57 × **renew1**, 47 × **renew2**, 65 × **cross**, 105 × **shift**, 49 × **retain** and 112 × **double**. Each entry names its earlier inputs and sample counts and gives the resulting coefficients, rounded outward at scale $10^{30}$ by the rules of Part IV, §4. For **D** both coefficients are rounded down.

For each entry the check recomputes the coefficients from the earlier entries by exact arithmetic and verifies the conditions stated in Parts IV to VI: the signs, $K\gt 1$ and $L\gt K+1$ for the samples, the savings of at least $6$, the overlap coefficient of at least $5/2$ and $\theta\le49/50$. The largest $\theta$ starts $0.979733732019091$, and the least overlap coefficient starts $2.557801062409655$. Lean makes this check too, with the rules proved as theorems.

## 4. The last step and the return to sets

The final **Z** is entry 532 and the final **J** is entry 567, counted from zero. With $\mathbf Z=(z_1,z_2,z_b)$ and $\mathbf J=(j,i)$ the scalar comparison of Part IV, §3 gives
```math
\beta=\frac{z_1+1+2j-i}{z_2+1+2j-i},
```
which is the fraction in (W1). Use Part I, §11 with $P_{\ast}$. For arbitrary finite-support $(X_0,Y_0)$ put $D=X_0-Y_0$ and $A=(P_{\ast}+1)X_0-P_{\ast}Y_0$. An independently sampled table for $A$ given $D$ makes the relation a graph, keeping the direction entropy unchanged and decreasing the averaged point entropies weakly. Each $A+(a/q)D$ gives the required projection after multiplication by a nonzero constant. The integer direction has coordinate sum $q$, so no direction is parallel to $(1,-1)$. Choose one representative per distinct difference of a finite nonempty $G$ and give the representatives equal mass. The difference entropy is the logarithm of the number of differences and each observation entropy is at most the logarithm of its projection size on $G$. Exponentiating gives $\mathrm{AK}(\beta)$ with implied constant one. The empty case is immediate.
