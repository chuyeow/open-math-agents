# Every A088643 row visits a positive fraction of its interval

There is an absolute constant $c>0$ such that the greedy prime-sum row starting at any positive integer $n$ visits at least $cn$ distinct integers. The conjecture asks for all $n$ integers.

More locally, for all sufficiently large $n$, write $w_0=\lfloor n/L\rfloor$ with $L=\lceil K\log n\rceil$ for a sufficiently large fixed $K$. For any integer interval $I=(s,s+W]\subseteq [1,n]$ of width $W\ge w_0$, the row visits at least
$$
c W^4/n^3
$$
of its entries. The same bound holds in a prefix as soon as it contains a move to a number at most $s$. In particular, by the first visit to the lower half, a positive fraction of the upper half has already been visited.

## What the greedy choice forces

Fix a prefix, and write $V(h)$ for the visited values in $(s,s+h]$. Assume $s+2h\le n$. Every member of $V(h)$ has a predecessor, since the row starts at $n>s+h$. Let $A$ be those predecessors and $k=|V(h)|$. The path has no repeated entries, so $|A|=k$. A predecessor can lie anywhere in $[1,n]$.

If $a\in A$ and $b\in(s+h,s+2h]$ has $a+b$ prime, then the prefix contains $b$. Indeed, $a$ chose a smaller value. An unused $b<n$ would have taken priority, and $b=n$ was visited at the start. Put $B=V(2h)$ and $P=\{p\le 2n:p\text{ prime}\}$. If every translated upper interval contributes at least $d$ primes, the number $e$ of pairs $(a,b)\in A\times B$ with $a+b\in P$ is at least $kd$.

## Counting four prime sums

Write $E(P)$ for the number of ordered quadruples of primes in $P$ satisfying $p_1+p_4=p_2+p_3$. Then
$$
 e^4 \le |A|^3 |B|^2 E(P).
$$

For $b\in B$ count its neighbors in $A$. Cauchy–Schwarz bounds $e^2$ by $|B|$ times the sum of the squared counts. This sum also counts the common neighbors of ordered pairs $(a,a')\in A^2$. Applying Cauchy–Schwarz again bounds $e^4$ by $|B|^2 |A|^2$ times the number of ordered rectangles with all four edges present. Repeated row or column indices are included. The rectangle with rows $a,a'$ and columns $b,b'$ supplies the four primes $a+b,a+b',a'+b,a'+b'$. Their diagonal sums are equal. These four values together with $a$ determine the rectangle, giving at most $|A|E(P)$ rectangles.

## The two prime estimates

1. For sufficiently large $n$, any integer interval $(x,x+h]\subseteq[0,2n]$ with $h\ge w_0$ contains at least $\lceil h/L\rceil$ primes. Indeed, for endpoints up to $2n$ the error in replacing the prime count by the logarithmic integral is $O(n/(\log n)^3)$, uniformly. Endpoints below $\sqrt n$ contribute $O(\sqrt n)$ to this error, with the logarithmic integral taken from 2 for endpoints above 2. The main integral is at least $(h-2)/\log(2n)$. Since $h\ge \lfloor n/L\rfloor$, the error is smaller than half of the main term for large $n$. A fixed large $K$ absorbs the constant and integer rounding. [Johnston and Yang, prime number theorem error bound](https://arxiv.org/abs/2204.01980)
2. There is an absolute $C$ with $E(P)L^4\le Cn^3$. Equation (1.1) in Green and Tao, with exponent 4, bounds the fourth power of the $L^4$ norm of the unweighted prime exponential sum up to $2n$ by $O(n^3/(\log n)^4)$. Expanding this integral counts exactly the ordered quadruples defining $E(P)$, by orthogonality. [Green and Tao, *Restriction theory of the Selberg sieve*, equation (1.1)](https://arxiv.org/pdf/math/0405581)

Combining the two counts and cancelling $k^3$ gives
$$
 k h^4 \le C n^3 |V(2h)|^2.
$$
For $k=0$ the inequality holds directly.

## Starting the count and doubling

At the terminal vertex $t$, every $b\in(s,s+w_0]$ with $t+b$ prime has already been visited, since the row has stopped. If $b=t$ it was visited directly. For the prefix version, use the predecessor of any visited successor at most $s$. Every such $b$ is larger than that successor. In either case the first prime estimate gives $|V(w_0)|\ge w_0/L$.

Choose $0<\delta\le\min(1,1/(256C))$. Since $Lw_0\le n$, the seed implies $|V(w_0)|\ge \delta w_0^4/n^3$. If $|V(h)|\ge \delta h^4/n^3$, the preceding inequality gives
$$
 |V(2h)|\ge \sqrt{\delta/C}\,h^4/n^3 \ge \delta(2h)^4/n^3.
$$
Double $h$ while $2h\le W$. The last width exceeds $W/2$, so $|V(W)|\ge (\delta/16)W^4/n^3$. Taking $s=0,W=n$ gives linear coverage. Decreasing the constant to include the finitely many smaller starts is valid because every row contains its starting point.

## Verification

`PrimeRectangles.lean` proves the fourth-power incidence inequality for any finite sets of natural numbers. `GreedyDensity.lean` connects it to actual prefixes of the repository's greedy walk. `LinearCoverage.lean` proves the integer doubling argument and the row result under the two explicit finite prime estimates. The published analytic bounds supply those estimates in the written proof.
