# A power bound on departures from decreasing order

Fix $0<\epsilon<3/8$ and set $\theta=5/8+\epsilon$. For every integer $b\ge1$ and $n>b$, run the greedy rule on $[b+1,n]$, starting at $n$. Its endpoint and every unvisited entry are at most
$$
b+C_\epsilon(1+b)^\theta .
\tag{4}
$$
The constant is uniform in $n$ and $b$. This shifted walk is precisely the prefix of the ordinary row before its first move to $[1,b]$, or the entire ordinary row if no such move exists. At a given step any available neighbor above $b$ has priority over all the smaller numbers. Thus (4) locates the remaining upper entries at each crossing, including for starts arbitrarily far above it.

For an ordinary row, write $y_i$ for entry $i$ and $j=n-i+1$. Then uniformly over all starts and positions,
$$
|y_i-j|\ll_\epsilon j^{5/8+\epsilon}.
\tag{5}
$$
Indeed let $m$ be the least entry so far. Immediately before first reaching $m$ the unused entries above $m$ were bounded by $m+O_\epsilon((1+m)^\theta)$ by (4), with the starting case $m=n$ direct. Both $y_i$ and $j$ now lie between $m$ and that upper bound: $j$ is exactly $m$ plus the number of entries above $m$ still unused. Use $m\le j$ and enlarge the constant for $m=1$.

## Prime estimates after translating the interval

Translate the vertices by $-b$, so an edge between coordinates $u,v$ requires $2b+u+v$ to be prime. At an active scale $H$ the sums being tested lie in $[2b+1,2b+4H]$. The three inputs in the [smaller-height proof](bounded-omissions.md) continue to hold uniformly for
$$
H\ge H_0(\epsilon),\qquad H\ge(2+b)^{5/8+\epsilon}.
$$

Here are details of the short-interval input. Write $L=\log(2b+4H)$, which is comparable to $\log H$ in this range. When $b\le H$, the ordinary major-arc and minor-arc argument applies on a long interval of size $O(H)$, using differences of partial sums. A partial sum ending at a small endpoint costs $O(H/L^D)$ trivially below $H/L^{D+2}$; above that point the Vaughan bound in the [untranslated proof](prime-discrepancy.md) has the same logarithmic saving after increasing its arc parameters.

When $b>H$, all relevant starting locations $X$ are comparable to $b$. For each prescribed fixed $K,D$, intervals of lengths $h\ge H/L^K$ satisfy $h\ge X^{5/8+\epsilon/2}$ for sufficiently large $H$. On any such interval $I$, the Fourier sum of $\Lambda$ differs from the Fourier sum of the *unshifted-in-the-prime-variable* weight
$$
F_Q(m)=\sum_{q\le Q}\mu(q)c_q(m)/\varphi(q)
$$
by $O_{\epsilon,K,D}(h/L^D)$ uniformly in the frequency, where $Q=\lfloor L^B\rfloor$ and $B$ is a sufficiently large fixed constant. Matomäki, Shao, Tao and Teräväinen give the required minor-arc bound in Corollary 1.3(ii), using its linear phase case. On intervals within the theorem's range, any larger-than-allowed exponential sum forces a rational approximation of denominator at most $L^{C(D,\epsilon)}$ and error at most $L^{C(D,\epsilon)}/h$. Choose $B$ larger than this exponent. Hence outside the arcs of width $L^{3B}/h$ about denominators at most $Q$ the required saving holds. [Matomäki, Shao, Tao and Teräväinen, *Higher uniformity of arithmetic functions in short intervals I. All intervals*](https://doi.org/10.1017/fmp.2023.28)

On a major arc about $a/q$, equation (1.6), with the constant phase and the paper's maximum over subprogressions, gives a uniform $O_C(h/L^C)$ error on replacing $\Lambda$ by $\Lambda^\sharp$ on each residue class in each prefix of $I$. Equation (3.11) supplies the main count $|I'|/\varphi(q)$ in every unit class on a prefix $I'$; its proof by the fundamental lemma has exponentially small relative error and $X^{o(1)}$ additive error for these polylogarithmic $q$. Prefixes shorter than $X^{\epsilon/4}$ can be bounded trivially. Every nonunit class modulo $q\le Q$ contributes zero for $\Lambda^\sharp$, since its sifting limit exceeds $Q$. Summing the classes and partially summing the slowly varying phase gives the major-arc main term $\mu(q)V_I(\alpha-a/q)/\varphi(q)$, with arbitrarily large logarithmic saving by first increasing $C$. The rational frequencies for $F_Q$ give the same approximation on these arcs and a minor-arc saving by the geometric-sum argument. For lengths above $X^{1-\eta}$, where $\eta>0$ is small compared with $\epsilon$ and $1-\theta$, split into comparable pieces in the theorem's range. Use the same $Q$ and sum the uniform Fourier errors for $\Lambda-F_Q$ on those pieces. [Same paper, Theorem 1.1(ii), Remark 1.2 and equation (3.11)](https://doi.org/10.1017/fmp.2023.28)

Consequently the [prime-discrepancy proof](prime-discrepancy.md) carries over as follows.

- **Interval counts.** In intervals of width at least $H/L^K$, use the progression estimate with $q=1$. For the error $O_D(H/L^D)$ in arbitrary endpoint differences, handle widths below $H/L^{D+2}$ trivially by the bound $\Lambda(m)\le L$. Proper prime powers contribute $O(\sqrt{2b+4H}\,L^3)$ throughout; this is smaller than $H/L^D$ for every fixed $D$.
- **Common neighbors.** For $a,c\in[1,2H]$ and $J\subset[1,H]$ of width $\gg H/L^K$, use the long Fourier sum on $I=[2b+1,2b+4H]$ and the short sum on $J'=2b+c+J$. On the minor arcs for the long sum there is the arbitrary logarithmic saving. On its major arcs partial summation and the progression estimate apply to both sums, since the frequency offset times either width is polylogarithmic. Alternatively sum the estimates for $F_Q$ on those arcs. The singular integral is $|J|$ since $J'+(a-c)\subset I$, and the singular series is still evaluated at $a-c$. The same Bessel and tail estimates therefore discard only $O(H/L^A)$ sources for any prescribed fixed $A$.
- **Edge weight.** In coordinate space the rational approximation is $F_Q(2b+u+v)$. Translation multiplies individual rational Fourier coefficients by phases of modulus one. The small-modulus matrix now has kernel $\mathbf1_{(r+s+2b,W)=1}/\varphi(W)$. Simultaneously translating both residue indices by $b$ gives the original matrix up to permutation. Its upper spectral gap remains $1/2$, and spacing within a residue class is unchanged. This gives the same edge bound (1) as in the untranslated proof.

Apply the descent argument in coordinates starting with $H=n-b$. The parity imbalance at a first crossing is still at most two, since the original visited entries alternate and the upper interval of available coordinates is consecutive. The chronological charges, inversion count, cut widths and number of disjoint segments are identical; prime weights of the form $\log(2b+a+u)$ lie between a fixed positive multiple of $\log H$ on the charged middle band and $O_\epsilon(\log H)$ everywhere. All inequalities have constants uniform in $b$. Iterate while $H\ge\max(H_0(\epsilon),(2+b)^\theta)$. At the first smaller height, the current coordinate and all unused coordinates are at most twice this threshold. If the initial height was already below it, this is immediate. Translating back gives (4).
