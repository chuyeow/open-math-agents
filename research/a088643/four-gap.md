# Exact restarts after prime gaps of four and two

Let $p$ be the largest prime below $2n$, and suppose the two preceding primes are $p-4$ and $p-6$. Put $m=p-n$ and $d=n-m$. Assume $m\ge5$ and $d\ge5$. After two sweeps the row reaches $m-2$. Its entire unused set is as follows.

| Displacement | Unused set at $m-2$ |
| --- | --- |
| $d\equiv1\pmod4$ | $[1,m-4]\cup\{m-1\}$ |
| $d\equiv3\pmod4$ | $[1,m-3]\cup\{m+1,n-1\}$ |

The two sweeps and all three restarts below are checked against the repository's greedy rule in [FourGap.lean](FourGap.lean).

For the first sweep, the initial entries alternate between $n-4j$ and $m+4j$. The first sum is $p$. The return sum is $p-4$, as the unique larger possible neighbor would repeat the entry that just departed. Write $d=4h+r$, with $r=1$ or $3$. After $2h+2$ moves the current entry is $m+r-4$. Its $p-4$ neighbor has already been used and its $p$ neighbor exceeds the allowed range. The $p-6$ edge takes it to $m-2+4h$.

The second sweep alternates between $A_i=m-2+4(h-i)$ and $B_i=m+r+2+4i$. For $0\le i<h$, the two sums along $A_i,B_i,A_{i+1}$ are $p$ and $p-4$. Their residue classes keep these entries distinct from the first sweep. The last entry is $A_h=m-2$. Listing the four residue classes visited gives the table.

- If $2m-3$ and $2m-5$ are prime and $r=1$, the next entries are $m-1,m-4$. The row then continues exactly as row $m-4$.
- If $2m-1$ is prime and $r=3$, the next entries are $m+1,n-1,m-3$. The last two sums are $p$ and $p-4$. The row continues as row $m-3$.
- If $2m-3$ and $2m-5$ are prime and $r=3$, then $2m-1$ is divisible by three. The next entries are $m-3,n-1,m+1,m-4$, and the row continues as row $m-4$.

In each restart the prefix contains exactly the numbers strictly above the smaller start. Thus the two rows omit precisely the same numbers. For example, rows 5,595 and 5,596 both continue as row 5,578. Among starts through one million, a separate sieve and direct replay found 13,230 that meet the hypotheses for the two sweeps and 728 that meet one of the three restart conditions. The proofs apply at arbitrary heights satisfying the indicated hypotheses.
