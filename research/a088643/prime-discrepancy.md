# Two estimates for primes on intervals

Write $L=\log H$, $e(\alpha)=\exp(2\pi i\alpha)$, and $\Lambda$ for the von Mangoldt function. All intervals below have integer endpoints. All implied constants are uniform in their location in $[1,4H]$. The exponent in each logarithmic saving is fixed before $H$ tends to infinity.

## Truncating the rational frequencies

For every fixed $D>0$ there is a fixed $B$ such that, with $Q=\lfloor L^B\rfloor$,
$$
F_Q(m)=\sum_{q\le Q}\frac{\mu(q)}{\varphi(q)}c_q(m),\qquad
c_q(m)=\sum_{\substack{b\bmod q\\(b,q)=1}}e(bm/q)
$$
satisfies $\sup_\alpha |\sum_{m=1}^{4H}(\Lambda(m)-F_Q(m))e(\alpha m)|\ll_D H/L^D$. The constant-frequency term is 1.

Take arcs of common radius $L^{3B}/H$ around the reduced fractions of denominator at most $Q$, working modulo one. They are disjoint for large $H$. Off these arcs, Dirichlet approximation with denominator at most $\lfloor H/L^{3B}\rfloor$ gives a denominator $q>Q$ (a harmless factor two in the arc radius handles rounding). Vaughan's bound gives $O((H/\sqrt q+H^{4/5}+\sqrt{Hq})L^4)$ for the von Mangoldt sum. Choose $B>2D+12$. On an arc about $b/q$, Siegel–Walfisz and partial summation give
$$
\sum_{m\in I}\Lambda(m)e((b/q+\theta)m)
=\frac{\mu(q)}{\varphi(q)}V_I(\theta)+O_C(H/L^C),
\qquad V_I(\theta)=\sum_{m\in I}e(\theta m)
$$
for any fixed $C$, uniformly on the arc and for every interval $I\subset[1,4H]$. For small partial-sum endpoints one can use the trivial bound below $\sqrt H$ and Siegel–Walfisz above it. The noncoprime residue classes contribute only powers of divisors of $q$. [Montgomery and Vaughan, chapter 18, major and minor arcs](https://personal.science.psu.edu/rcv4/571s25/montgomery-vaughanII.pdf) · [Tao, *Every odd number is the sum of at most five primes*, equation (1.3), the classical Vaughan bound](https://www.ams.org/mcom/2014-83-286/S0025-5718-2013-02733-0/S0025-5718-2013-02733-0.pdf) · [Tao, Siegel–Walfisz theorem](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/)

Expanding $F_Q$ gives translates of $V_I$, with coefficients of total absolute value at most $Q$. On a major arc the matching translate has the indicated coefficient. Each other rational frequency is at distance at least $1/(2Q^2)$, so together they contribute $O(Q^3)$. Off all the arcs the total is $O(QH/L^{3B})$ by the geometric-sum bound. These estimates prove the stated approximation on $I=[1,4H]$.

## Common neighbors of one vertex and almost every other vertex

Let $c,a\in[1,2H]$, let $J\subset[1,H]$ have width $Y\ge H/L^K$, and fix $c$ and $J$. For every fixed $A,K>0$, all but $O_{A,K}(H/L^A)$ of the integers $a$ of the parity of $c$ have
$$
\#\{b\in J:c+b\text{ and }a+b\text{ are prime}\}\gg Y/L^2 .
$$
The implied positive lower constant can be made absolute. The exceptional set may depend on $c,J$.

Put $I=[1,4H]$, $J'=c+J$, and $d=a-c$. The Fourier coefficient at $d$ of the product of the von Mangoldt sum on $I$ with the conjugate sum on $J'$ counts the weighted pairs with difference $d$. On the minor arcs the sum of the squared coefficients is $O_C(H^3/L^C)$ for any prescribed $C$, by the preceding minor-arc bound, Bessel's inequality and $\sum_{m\in J'}\Lambda(m)^2\ll HL^2$. Increase $B$ for the required $C$. Outside $O_{A,K}(H/L^A)$ shifts the minor-arc contribution has absolute value smaller than any prescribed fixed multiple of $Y$.

On the major arcs use the two interval approximations just proved. Their error in each coefficient is $O_C(H/L^C)$ with arbitrarily large $C$ by taking the Siegel–Walfisz precision high enough to absorb the polylogarithmic total arc width times $H$. The result is the integral of $V_I\overline{V_{J'}} e(-d\theta)$ on the central arc, times $\sum_{q\le Q}\mu(q)^2c_q(d)/\varphi(q)^2$. Extending that integral to the full circle costs $O(H/L^{3B})$ by the geometric-sum bound $|V|\ll1/\|\theta\|$. Even the crude bound $O(Q)$ for the multiplier suffices. The extended integral is $Y$, since $J'+d\subset I$.

For $d\ne0$ even, the full singular series is at least $2\prod_{p>2}(1-(p-1)^{-2})>0$. Indeed the Euler factor is $1+1/(p-1)$ if $p\mid d$ and $1-1/(p-1)^2$ otherwise. The average absolute tail beyond $Q$ for $1\le |d|\le2H$ is $O(Q^{-1/4})$. For squarefree $q$ put $h=(q,d)$, $j=q/h$. The absolute summand is $1/(\varphi(h)\varphi(j)^2)$. On averaging, $h\mid d$ gives a factor at most $1/h$ up to an absolute constant. Either $h>\sqrt Q$ or $j>\sqrt Q$. Summing the two tails with $\varphi(k)\gg k^{7/8}$ gives the claimed bound. Markov's inequality discards $O(HQ^{-1/4})$ shifts; choose $B$ large compared with $A,K$. Discard $d=0$ as well. Terms with a proper prime power in either argument contribute $O(\sqrt H L^3)=o(Y)$. Each remaining weight is at most $\log^2(4H)$, proving the assertion.

## An upper bound for the prime-edge weight of an arbitrary set

For $S\subset[1,H]$ put $k=|S|$. Write $I(S)$ for the number of pairs consisting of a visited $z\in S$ and a missing $u>z$ in $[1,H]$. For every fixed $D>0$, uniformly in $S$,
$$
\sum_{x,y\in S}\Lambda(x+y)
\le k^2+(1+o_D(1))I(S)+O_D(H^2/L^D).
\tag{1}
$$

The uniform Fourier approximation above replaces $\Lambda$ by $F_Q$ at cost $O_D(H^2/L^D)$, by integration against the square of the sum over $S$ and Parseval. Put $u=(\log\log H)^6$, $W=\prod_{p\le u}p$ and $R=\max(W,Q)=H^{o(1)}$. The periodic weight $P_W(m)=(W/\varphi(W))\mathbf1_{(m,W)=1}$ has exactly the same expansion as $F_Q$, summed over divisors of $W$. This follows by multiplying the single-prime identities. The difference contains only reduced frequencies of denominator $q>u$, each with absolute coefficient $1/\varphi(q)\ll u^{-1/2}$.

Here is the required control of their total contribution. Set $E=I(S)+H^2/L^D$, let $T$ be the top $k$ integers, and write $g=\mathbf1_S-\mathbf1_T$. The sum of the distances of the points in $S\triangle T$ from $H-k+1/2$ is exactly $I(S)$. This follows by subtracting the sum of the elements of $S$ from the sum of the elements of $T$; the two sides of the cut have equal numbers of displaced points. Split $g$ into a central interval of radius $\lceil\sqrt E\rceil$ and dyadic intervals on either side, stopping at the endpoints. The number of pieces is $O_D(1+\log\log H)$. Apply the additive large sieve to the reduced nonzero frequencies of denominator at most $R$, spaced at least $1/R^2$ apart. On each piece of length $l$ the sum of squares is at most $(l+O(R^2))\sum |g|^2$. Summed over the pieces, this is $O(E)$: the central cost is $O(E)$, and outside it the length is at most twice the distance to the cut. The $R^2$ costs total at most $O(R^2 H)=o(E)$. Cauchy–Schwarz to combine pieces gives $O_D((1+\log\log H)E)$. For the interval $T$ each nonzero coefficient is $O(R)$ and there are $O(R^2)$ of them, which adds at most $O(R^4)=o(E)$ after using $|x+y|^2\le2|x|^2+2|y|^2$. Multiplication by $u^{-1/2}$ gives $o_D(E)$. Thus $F_Q$ can be replaced by $P_W$ at that cost. [Montgomery and Vaughan, *The large sieve*, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

Finally put $s_r=|\{z\in S:z\equiv r\bmod W\}|$ and $V=\sum_r(s_r-k/W)^2$. The matrix $\mathbf1_{(r+t,W)=1}/\varphi(W)$ fixes constants and its largest eigenvalue on their orthogonal complement is at most $1/2$. Over a prime factor $p$, its action on mean-zero vectors is negative reflection divided by $p-1$. Tensoring by the Chinese remainder theorem gives the bound, since the mode involving only 2 has eigenvalue $-1$. Consequently the sum for $P_W$ is at most $k^2+WV/2$. Spacing within each residue gives $2\sum_{z\in S}(H-z)\ge W\sum_rs_r(s_r-1)=k^2+WV-Wk$, while its left side is $k(k-1)+2I(S)$. Hence $WV\le2I(S)+(W-1)k$. The last additive term is $H^{1+o(1)}$. Substitution proves (1). The finite spacing and inversion identities are verified in [PrefixInversions.lean](PrefixInversions.lean).
