# A uniform bound on every omitted number

There is an absolute integer $K$ such that for every positive start $n$, the greedy prime-sum row visits every integer $v$ with $K<v\le n$. Its last entry is also at most $K$. Thus any failure of A088643 has to leave a number in the same finite initial interval, regardless of how large the row starts. The proof gives no numerical value of $K$. Proving coverage for all starts below a finite bound does not by itself settle what happens to a small number in a row with a larger start.

## A state that can be reproduced at a smaller height

Let $H$ be a large integer, $l=\log H$ and $e=H/l^8$. Consider the row immediately after its first visit $x$ to $[1,H]$, allowing the starting entry itself. Suppose
$$
0.9H\le x\le H,\qquad
\#\{\text{still unused entries above }H\}\le e,\qquad
\text{all still unused entries are at most }2H .
\tag{2}
$$
Every other number in $[1,H]$ is fresh. We will find an integer $t\in[H/2,2H/3]$ at which the first visit to $[1,t]$ satisfies (2) with $H$ replaced by $t$. All error estimates in the proof depend only on $H$, even when the original start $n$ is much larger.

### A budget for moves that pass earlier, smaller neighbors

Take any prefix of the segment beginning with $x$. Let $S$ be its set of vertices, $L=S\cap[1,H]$, and $F=S\setminus L$. Write $C_0,C_1$ for the sources of moves whose next entry is at most $H$ or greater than $H$, respectively. The last entry $d$ has no outgoing move in the prefix. Thus $S=C_0\sqcup C_1\sqcup\{d\}$ and $|C_1|=|F|\le e$. Use weight $w(m)=\log m$ at primes and zero elsewhere. Write $E(A,B)=\sum_{a\in A,b\in B}w(a+b)$.

At every move $a\to z$, count in $P$ the weights $w(a+b)$ for each earlier segment vertex $b$ at most $\min(z,H)$. Count a vertex at the source time as well if desired. For a low move, all prime neighbors in $(z,H]$ and in $F$ have already occurred by its source time. These vertices were initially fresh except for the included first vertex $x$, and each unused neighbor would outrank $z$. The charged pairs for one departure are disjoint. Each unordered pair of distinct vertices is charged at most once, at the departure of its later member. The possible loop at 1 contributes $O(1)$. Consequently
$$
P+\sum_{a\to z,\ z\le H}\sum_{b=z+1}^H w(a+b)+E(C_0,F)
\le \tfrac12 E(S,S)+O(1).
$$
Expanding the right side and subtracting $E(C_0,F)$ leaves
$$
\tfrac12 E(L,L)-\tfrac12E(F,F)+E(C_1,F)+E(\{d\},F)+O(1).
$$
The last two edge sums are at most $(e+1)e\log(4H)$. The prime number theorem for the Chebyshev function replaces each inner interval sum on the left by $H-z+O_D(H/l^D)$, uniformly since $a\le2H$. Adding the missing starting height $H-x$ costs at most $H$. There are at most $2H$ moves. Apply inequality (1) of the [prime-discrepancy estimates](prime-discrepancy.md) to $L$, using $w\le\Lambda$. The identity $2\sum_{z\in L}(H-z)=|L|(|L|-1)+2I(L)$ counts inversions within $[1,H]$. Taking $D=24$ and absorbing $o(1)I(L)$ proves, uniformly for each prefix,
$$
I(L)+P\ll e^2 l .
\tag{3}
$$
In particular the total $P$ for the entire segment has this bound. The logarithms in $w$ use only arguments at most $4H$. [Johnston and Yang, estimates for the prime number theorem](https://arxiv.org/abs/2204.01980)

### The number and location of unused entries at a first crossing

For integer $t\in[H/4,4H/5]$, denote by $T(t)$ the prefix immediately before the first move to a value at most $t$. This move exists. If the row stopped without crossing, its last vertex $a\le2H$ would have a prime-sum neighbor among the still fresh numbers in $[1,t]$, by the prime number theorem. The segment began above $t$.

At $T(t)$, the number of unused entries above $t$ is $O(el)$. To prove this put $D=\lceil C e l\rceil$. The source $c$ of the crossing has $\gg D/l$ prime-sum neighbors in $(t,t+D]$. They are already visited, all within the segment. If more than $2D$ entries in $(t,H]$ remained unused, at least $D$ would be above $t+D$. This gives $I(L)\gg D^2/l$, contrary to (3) when the fixed $C$ is sufficiently large. There are at most $e$ other unused entries above $H$.

Put $w_0=\lceil e l^3\rceil$. Whenever $t,t+w_0$ are in the preceding range, **no entry greater than $t+w_0$ remains unused at $T(t)$**. In fact the interval $(t,t+w_0]$ was fresh at $T(t+w_0)$, and all but $O(el)$ of its entries have been visited at $T(t)$. If $v>t+w_0$ survived, then $v\le2H$ and the prime number theorem gives $\gg w_0/l$ neighbors of $v$ in this interval. All but $O(el)$ were visited during the intervening moves. Except possibly for the last vertex of the prefix each had a distinct successor strictly larger than $v$. At $T(t+w_0)$ there were only $O(el)$ slots above $t+w_0$, while $w_0/l\gg el^2$. This is impossible. The same counting excludes simultaneous crossings separated by $w_0$ in this range.

### Finding a crossing with few enough unused entries

Suppose that at $T(t)$ more than $e/3$ entries remain above $t$, where $H/2\le t\le2H/3$. Their even and odd counts differ by at most two. Indeed, all entries of the original prefix, including those before $x$, lie in $(t,n]$, the full interval has parity imbalance at most one, and the row alternates parity. Remove the interval $(t,t+e/20]$ from consideration. At least $e/12$ surviving entries of each parity still exceed $t+e/20$ for large $H$. By the preceding upper bound they all occur by $T(t-w_0)$.

Let $c$ be the source of the crossing at $t$. Every $b\in J=(t,t+\lfloor e/30\rfloor]$ with $c+b$ prime has already been visited at $T(t)$, within the segment starting at $x$. Consider later moves $a\to z$ which visit one of the surviving entries $z>t+e/20$ of parity opposite $c$. There are at least $e/12$ such moves. Their distinct sources $a$ have the parity of $c$. By the [estimate for prime pairs with almost every even difference](prime-discrepancy.md), all but $O(H/l^{12})$ of these sources have $\gg e/l^2$ entries $b\in J$ with both $c+b$ and $a+b$ prime. Use the estimate with width exponent 9 and exception exponent 12. For each such pair, $b<z$ was already present when $a$ departed. It contributes $\log(a+b)\gg l$ to $P$. Thus the moves from $T(t)$ to $T(t-w_0)$ contribute $\gg e^2/l$ to $P$.

Select integer thresholds in $[H/2,2H/3]$ spaced $2w_0$ apart. The corresponding move segments are disjoint, and there are $\gg H/w_0$ of them. If every threshold had more than $e/3$ unused entries above it, their total contribution to $P$ would be
$$
\gg (H/w_0)e^2/l \gg H e/l^4 .
$$
This exceeds the budget $O(e^2 l)$ by an unbounded factor since $H/e=l^8$. There is therefore a $t$ with at most $e/3$ unused upper entries. This is at most $t/(\log t)^8$. Every unused entry at $T(t)$ is at most $t+w_0<2t$. Its next move lands at $x'\in(t-w_0,t]$. Otherwise $T(t-w_0)=T(t)$, when all $w_0$ middle entries would still be fresh, contrary to the $O(el)$ bound at $T(t-w_0)$. Hence $x'\ge0.9t$. This proves (2) anew.

## Iteration and the remaining finite range of values

Choose an absolute $H_*$ large enough for all preceding estimates. Start at $H=n$, $x=n$, with zero unused upper entries. As long as $H\ge H_*$, reproduce (2) at a smaller height between $H/2$ and $2H/3$. This iteration ends with $H<H_*$. At that time the current entry and every unused entry are at most $2H_*$. Subsequent moves choose among these entries, so the endpoint and every omitted value are at most $K=\lceil2H_*\rceil$. Starts below $H_*$ meet the same conclusion directly.

Lean checks the chronological budget and the cancellation for high sources in [LocalCharges.lean](LocalCharges.lean). It also checks the final iteration in [RestartDescent.lean](RestartDescent.lean), assuming the smaller-height estimate. The analytic estimates and the proof of that estimate are written arguments. A proof that every possible terminal state covers the remaining small entries is still needed for the original conjecture.

## How close each entry stays to decreasing order

For every fixed $A>0$, uniformly in the original start, the following holds at every sufficiently large integer $m<n$. The row crosses $m$. At $T(m)$ there are $O_A(m/(\log m)^A)$ unused entries above $m$, and each is at most $m+O_A(m/(\log m)^A)$. A row starting far above $m$ satisfies the same bound as one starting just above it.

In the proof use $e=H/(\log H)^b$ with $b>\max(8,A+3)$, take the error exponent in (1) larger than $2b+2$, and take the prime-pair exception and width exponents larger than $b+1$. The dirty-threshold contradiction has margin $(\log H)^{b-5}$. This reproduces the smaller-height estimate with the same exponent $b$. The upper bound at $T(t)$ is $t+O(H/(\log H)^{b-3})$ and the count is $O(H/(\log H)^{b-1})$.

If $n>4m$, descend to the first selected height $H\le4m$. Its predecessor exceeded $4m$, so $2m<H\le4m$. Then $m\in[H/4,H/2)$ and the two crossing bounds apply. If $n\le4m$, use $H=n$, with initial entry $n$ and no high outliers. The crossing argument works all the way up to $t<n$ in this initial state. When $t+D>n$ the count bound follows directly, and when $t+w_0\ge n$ the bound on the largest unused entry follows directly. Thus all constants depend on $A$ alone.

In particular, let $y_i$ be entry $i$ and put $j=n-i+1$, its value in perfectly decreasing order. There is a constant $C_A$ such that for every row and every position in it,
$$
|y_i-j|\le C_A\,j/(\log(2+j))^A .
$$
Indeed, let $m$ be the smallest entry seen by position $i$. All $m-1$ smaller numbers remain untouched, so $j=m+\#\{\text{still unused numbers above }m\}$. At the first visit to $m$ the upper unused entries satisfy the two bounds just proved. Every later entry before the next new minimum is drawn from them. If $m$ is below the fixed threshold of the estimates, use the uniform bound on remaining entries at the first crossing of that threshold. This bounds $j$ and $y_i$ absolutely in those cases, which can be absorbed by increasing $C_A$.

A consequence for the reversed rows is that every sequence of starts tending to infinity has a subsequence whose reversed rows agree eventually at each fixed position. Every such limit is an injective infinite sequence with cofinite image. To see this, first take a subsequence on which the omitted set is fixed, using its uniform finite bound. Write $d$ for that set's size. At reverse position $r$, the decreasing-order coordinate above is $j=d+r$, so the possible entries form a finite set independent of the start. Diagonal extraction gives the limit. For a fixed integer in the image of the rows, the bound with $A=1$ also bounds its possible reverse positions, since $j-Cj/\log(2+j)$ tends to infinity. It therefore occurs in the limit. The prime-sum rule for each finite reverse prefix persists under stabilization. Uniqueness of the limit and identification with the particular OEIS sequence remain open here. [OEIS discussion of A132075](https://oeis.org/A132075)
