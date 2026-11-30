# Every fixed upper fraction is completely covered

For each fixed $0<\varepsilon<1$, there is an $n_0(\varepsilon)$ such that every row starting at $n\ge n_0(\varepsilon)$ visits **every integer from $\lceil\varepsilon n\rceil$ through $n$**. Equivalently, if the largest omitted value is taken to be zero for a complete row, its ratio to $n$ tends to zero. A counterexample could still have a small omitted value.

Throughout, the row starts at $n$ and chooses the largest unused prime-sum neighbor. All logarithms are natural. Constants in the first estimate below are absolute. Constants in the last two steps may depend on the fixed interval widths as fractions of $n$.

## 1. How far a prefix can be from the top of the interval

For a prefix with visited set $S$ and $k=|S|$, let $I(S)$ count pairs $(z,u)$ with $z\in S$, $u\in[1,n]\setminus S$ and $z<u$. There is an absolute $\beta>0$ such that, uniformly over all prefixes,
$$
I(S)\ll n^2/(\log n)^\beta .
$$

At each move $a\to z$, all $u>z$ with $u\le n$ and $a+u$ prime have already been visited. Weight such an edge by $\log(a+u)$. Its contribution, summed over the full interval $z<u\le n$, is $n-z+O_B(n/(\log n)^B)$ for every fixed $B$. This follows by differencing the prime number theorem for the Chebyshev $\vartheta$ function, uniformly for endpoints at most $2n$. An unordered edge between distinct entries can be billed at most once, when the later endpoint departs. A loop can only occur at $1+1=2$. Bounding the prime weights above by the von Mangoldt weights gives
$$
2\sum_{z\in S}(n-z)\le \sum_{a,b\in S}\Lambda(a+b)+O_B(n^2/(\log n)^B).
$$
The starting entry contributes zero. The exact charging inequality with a general nonnegative prime-supported weight is verified in **HeightEnergy.lean**. [Johnston and Yang, prime number theorem error estimates](https://arxiv.org/abs/2204.01980)

Take $N=2n$, $w=(\log N)^{1/100}$, $W=\prod_{p<w}p$, and write $s_r=|\{z\in S:z\equiv r\bmod W\}|$. She's Lemma 2.6 replaces the double sum by
$$
W\sum_{r,t} K_{rt}s_rs_t+O(n^2/(\log n)^\beta),\qquad
 K_{rt}=\frac{\mathbf1_{\gcd(r+t,W)=1}}{\varphi(W)}.
$$
Here $W=n^{o(1)}$. The symmetric matrix $K$ fixes constant vectors. On their orthogonal complement its largest eigenvalue is at most $1/2$. To see this, the Chinese remainder theorem gives a tensor product over $p\mid W$. The local operator sends $f(x)$ to the average of $f(y)$ over $y\ne-x$. On mean-zero functions it is reflection times $-1/(p-1)$. Thus a nonconstant mode involving an odd prime has eigenvalue of absolute value at most $1/2$. The mode involving only $p=2$ has eigenvalue $-1$. [She, *Hamiltonicity in graphs defined by primes and primitive elements*, Lemmas 2.6 and 3.2](https://arxiv.org/html/2609.19114v1)

Set $V=\sum_r(s_r-k/W)^2$. The preceding upper bound is $k^2+WV/2+O(n^2/(\log n)^\beta)$. Within one residue class the distinct distances $n-z$ differ by at least $W$. Their sum is at least $W s_r(s_r-1)/2$. Summing gives the lower bound
$$
2\sum_{z\in S}(n-z)\ge k^2+WV-Wk.
$$
Combining the two bounds gives $WV\ll n^2/(\log n)^\beta$. Finally,
$$
\sum_{z\in S}(n-z)=\binom{k}{2}+I(S),
$$
since an integer above $z$ is either visited or unvisited. This proves the uniform estimate.

It follows already that $|R|/n\to1$ for the completed row $R$. Otherwise at least $\varepsilon n$ entries are missing along a subsequence. At least $\varepsilon n/2-O(1)$ of them are above $\varepsilon n/2$, while the linear coverage theorem gives $\gg_\varepsilon n$ visited points below that height. Their pairs contradict the prefix estimate. [Linear coverage proof](linear-coverage.md)

## 2. Few upper entries remain at a first crossing

For a height $m$ which is a fixed positive fraction of $n$, bounded away from $n$, let $T(m)$ be the prefix ending **immediately before** the first move to an entry at most $m$. These crossings exist for all sufficiently large $n$ by linear coverage in the bottom interval. All numbers at most $m$ are fresh in $T(m)$.

There are $O(n/(\log n)^\lambda)$ unused numbers above $m$ in $T(m)$ for some absolute $\lambda>0$. To see this, take $D=\lfloor n/(\log n)^\lambda\rfloor$ with $0<\lambda<\min(1,\beta/5)$. In the prefix including that first move, at least $cD^4/n^3$ members of $(m,m+D]$ have been visited by the prefix version of linear coverage. If more than $2D$ upper numbers were still unused, at least $D$ would exceed $m+D$. This would give at least $cD^5/n^3$ inversions, contradicting Step 1. The crossing move leaves the set of unused entries above $m$ unchanged. [Prefix bound and proof](linear-coverage.md)

## 3. Two later crossings clear the upper entries

Set $m=\lceil\varepsilon n\rceil$, $m_1=\lfloor3m/4\rfloor$ and $m_2=\lfloor m/2\rfloor$. Consider two consecutive segments, from $T(m)$ to $T(m_1)$ and from $T(m_1)$ to $T(m_2)$. In each segment write $M$ for its starting height and $M'$ for its ending height. We count the moves after the first prefix through the second prefix, before its crossing move.

Each segment contains at least $d_\varepsilon n$ moves for some $d_\varepsilon>0$. In the prefix including the first move to a value at most $M'$, the linear coverage bound gives this many visits in $(M',M'+\lfloor(M-M')/2\rfloor]$. All were fresh at the start and the last, crossing move is outside this interval. This also proves that the two crossings are distinct.

Choose a sufficiently small fixed $\tau>0$ compared with $d_\varepsilon$ and $M/n$. In that segment at most $\tau n+o(n)$ successors can exceed $h=\lfloor M-\tau n\rfloor$. Indeed, at the start only $O(n/(\log n)^\lambda)$ values above $M$ are available, and $(h,M]$ has at most $\tau n+1$ elements. By alternation and distinctness, each parity has $\gg_\varepsilon n$ different predecessors whose successors are at most $h$.

Fix a candidate $v\ge m$. Use the predecessors of its parity and the fresh interval $J=(h,M]$. The two-prime estimate gives $\gg_\varepsilon n/\log n$ different $b\in J$ with $v+b$ prime which were visited in this segment. The proof of that estimate applies to any interval $J\subseteq[1,n]$ of fixed positive proportional length bounded away from zero. Changing its endpoints changes only the box in the first and second moments. Each such $b$ is visited by the time its associated predecessor takes a smaller successor, and freshness excludes visits before the segment. [Two-prime estimate](top-band.md)

Suppose $k=\lceil\log n\rceil$ distinct candidates strictly above $m$ survive the first segment. For each choose a set $B_v$ of $\lfloor d n/\log n\rfloor$ such visited neighbors, with a fixed $d>0$ small enough for all candidates. For distinct $v,v'$, the common-neighbor upper sieve gives
$$
|B_v\cap B_{v'}|\ll n(\log\log n)^2/(\log n)^2 .
$$
It applies to same-parity shifts by She's Lemma 2.4, enlarging the ambient interval to the next even integer if necessary. Opposite-parity candidates have no common neighbor in $J$ for large $n$. Applying Cauchy–Schwarz to the multiplicities of the $B_v$ gives
$$
\left|\bigcup B_v\right|
\ge \frac{\left(\sum_v |B_v|\right)^2}{\sum_{v,v'}|B_v\cap B_{v'}|}
\gg_\varepsilon \frac{n}{(\log\log n)^2}.
$$
The diagonal terms in the denominator total $O(n)$. [She, prime codegree upper bound, Lemma 2.4](https://arxiv.org/html/2609.19114v1)

Except possibly for the last entry in the segment, each member of this union chose a distinct successor larger than a still-unvisited candidate, hence larger than $m$. There were only $O(n/(\log n)^\lambda)$ such slots at the start. This contradiction leaves fewer than $\lceil\log n\rceil$ unused entries strictly above $m$ at $T(m_1)$.

If any $v\ge m$ remains unused through the second segment, the same fresh-neighbor argument supplies $\gg_\varepsilon n/\log n$ different neighbors. All but possibly the last need distinct successors strictly greater than $v$, but fewer than $\lceil\log n\rceil$ slots above $m$ remained when this segment began. This final contradiction proves the claim, including $v=m$.

The argument uses fixed positive proportions when invoking the prime estimates. It gives no cutoff uniform as $\varepsilon$ tends to zero. The finite charge and prime-pair reductions have Lean proofs. The asymptotic estimates and their two-segment application here are a written proof.
