# An interval that every sufficiently large row must cover

There exist absolute constants $\eta>0$ and $n_0$ such that, for every $n\ge n_0$, the row starting at $n$ visits **every integer** $v$ with
$$
n-\eta n/\log n\le v\le n.
$$

This gives individual entries, including $n-1$, for all sufficiently large starts. The proof also shows that **every** $v\in[1,n]$ has at least a constant times $n/\log n$ prime-sum neighbors in the row. The constants and the threshold are unspecified.

## From a long row to a set of predecessors

Write $c>0$ for the absolute lower bound on the fraction visited, taking $c\le1$. Put $\delta=c/8$ and $h=\lfloor(1-\delta)n\rfloor$. Fix $1\le v\le n$. Let $A$ consist of predecessors of parity $v\bmod 2$ whose successors are at most $h$. The row alternates parity, since distinct positive entries summing to a prime have odd sum. At least $\lfloor(|R|-1)/2\rfloor$ predecessors have the required parity, and at most $n-h$ of them have a successor above $h$. Thus $|A|\ge cn/4$ for sufficiently large $n$. For every $a\in A$, each $b\in(h,n]$ with $a+b$ prime was already visited when $a$ chose its successor. [Linear coverage proof](linear-coverage.md)

## Two prime sums at the same upper entry

Fix constants $\alpha,\delta>0$ with $\delta<1$. For any $A\subseteq[1,n]$ consisting of values of the parity of $v$, with $|A|\ge\alpha n$, the number of ordered pairs $(a,b)$ with
$$
a\in A,\qquad (1-\delta)n<b\le n,\qquad v+b,\ a+b\text{ both prime}
$$
is at least $\gamma n^2/\log^2 n$ for all large $n$, where $\gamma>0$ depends only on $\alpha,\delta$. This holds uniformly for $v\in[1,n]$.

To prove the count, choose a fixed cutoff $w\ge3$ and let $W$ be the product of the primes up to $w$. Averaging over the $W/2$ parity-compatible residue classes gives a residue $r\bmod W$ in which $A$ contains at least an $\alpha$ fraction of the class in $[1,n]$, for large $n$. Choose $s\bmod W$ with both $s+v$ and $s+r$ coprime to $W$. Modulo 2 the two forbidden residues coincide. At each odd prime at most two residues are forbidden, so the Chinese remainder theorem supplies $s$.

Let $U$ be the integer interval of $u$ with $a=r+Wu\in[1,n]$, and let $J$ be the integer interval of $z$ with $b=s+Wz\in((1-\delta)n,n]$. Define
$$
Z(u)=\sum_{z\in J}\Lambda(v+s+Wz)\Lambda(r+s+W(u+z)),
\qquad M=|J|\big(W/\varphi(W)\big)^2 .
$$
With $u$ uniform in $U$,
$$
\mathbb E Z=(1+o(1))M,\qquad
\mathbb E Z^2=\left(\prod_{p>w}(1+(p-1)^{-3})+o(1)\right)M^2.
$$

These are applications of Green and Tao's unconditional Corollary 1.7. The two linear parts in the first moment are independent. The four in the second moment are proportional to $z,z+u,z',z'+u$. They are pairwise nonproportional and have rank three, so the system has codimension one. The summation regions are boxes and all four forms are positive there. With $W$ fixed, their linear coefficients are bounded and their constant terms are $O(n)$, as allowed in the paper's size norm. The error is uniform in $v$. The diagonal $z=z'$ is included.

At $p\mid W$ every form is a unit and contributes $p/(p-1)$. At $p>w$, scaling and translating the variables identifies the second-moment forms with $x,x+d,x',x'+d$ modulo $p$. For $d=0$ there are $(p-1)^2$ admissible pairs $(x,x')$. For each of the other $p-1$ choices of $d$ there are $(p-2)^2$. Dividing by $p^3$ and multiplying by $(p/(p-1))^4$ gives $1+(p-1)^{-3}$. The two independent first-moment forms have local factor 1. [Green and Tao, *Linear equations in primes*, Corollary 1.7 and the local factors in §1](https://annals.math.princeton.edu/2010/171-3/p08)

Choose $w$ large enough that the infinite product differs from 1 by less than $\alpha/32$. For all sufficiently large $n$, the proportion of $u$ for which $Z(u)<M/2$ is less than $\alpha/2$, by the second moment of $Z-M$. Hence at least $\alpha |U|/2$ members of the chosen class belong to $A$ and meet the lower bound. Discard $a=v$ if present. For any fixed $a$, the contribution of proper prime powers to $Z(u)$ is $O(\sqrt n\,\log^3 n)$, since each of the two arguments is injective in $z$ and at most $2n$. This is $o(M)$ for fixed $W,\delta$. Each genuine prime pair weighs at most $\log^2(2n)$, proving the asserted lower bound.

## From pairs to required visits

For a fixed $b$ there are at most $\pi(2n)=O(n/\log n)$ choices of $a$ with $a+b$ prime. Dividing the pair count by this maximum gives $\gg n/\log n$ distinct visited $b$ with $v+b$ prime. All implicit constants are uniform in $v$.

If $v<n$ were omitted, none of those $b$ could be terminal, since the row could then take $v$. Each such $b$ had a distinct successor strictly larger than $v$. There are at most $n-1-v$ possibilities, since $n$ was used at the start. Taking $\eta$ smaller than the constant in the neighbor bound proves the theorem. The starting entry $n$ is already present.

As a consequence, the entire reflected opening interval $[p-n,n]$ is covered for all sufficiently large $n$, where $p$ is the largest prime below $2n$. The prime number theorem with error term gives $2n-p=o(n/\log n)$, for instance by applying it to an interval of width $n/\log^2 n$. [Johnston and Yang, prime number theorem error estimates](https://arxiv.org/abs/2204.01980)

The finite predecessor count and the implication from the pair estimate to coverage are checked in Lean in **ParitySources.lean** and **TopNeighbors.lean**. The prime-distribution argument above uses the published corollary. The conjecture remains open for entries below the guaranteed interval.
