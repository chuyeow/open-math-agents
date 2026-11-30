# A finite endgame at the first crossing of 25

Immediately before the first move into $[1,25]$, suppose the current entry and every unused number are at most 42. Then the original row covers every number from 1 to its start. This holds for arbitrarily large original starts and is checked in [CrossingGate.lean](CrossingGate.lean).

To see what the calculation ranges over, let $c$ denote the current entry and $S$ the unused set. Every number from 1 to 25 is in $S$, while $c\in[26,42]$. Every remaining member $u$ of $[26,42]$ is different from $c$ and has $u+c$ composite, since the next selected entry is at most 25. In the full unused set the number of odd entries minus the number of even entries is $1-(c\bmod2)$. This identity follows from the initial interval and the alternation of the row.

Enumerating the subsets subject to these constraints gives 8,679 pairs $(c,S)$. Starting at $c$ and repeatedly removing the largest prime-sum neighbor consumes all of $S$ in every case. The kernel-checked calculation uses a verified prime bit table and the previously verified smaller ordinary rows for exact restarts. A separate enumeration of the pairs found 8,543 completions ending at 1 and 136 ending at 3. The correctness theorem concerns coverage.

At cap 43 the same local conditions allow $c=29$ and
$$
S=[1,25]\cup\{26,28,34,35,40,41,43\}.
$$
The next entry is 24. The continuation ends at 5 and leaves 1 and 4 unused. Its full list, including the initial 29, is
$$
29,24,43,40,21,26,41,20,23,18,35,12,25,34,19,28,15,22,9,14,17,6,13,16,7,10,3,8,11,2,5 .
$$
Lean proves that this is the unique failing state allowed by the displayed conditions at cap 43. It also checks the two omitted values. To reach it from an earlier upper entry $d$, the prime $d+29$ must outrank every available prime sum with a larger successor. The least possible $d>25$ for this single preceding move is 50. Thus every original row satisfying the cap of 43 and having a preceding upper entry at most 49 finishes. These are the theorems `mask_classification`, `exceptional_omissions` and `finish_with_previous` in [CrossingGate.lean](CrossingGate.lean).

The [reverse extension argument](reverse-extensions.md) shows why looking back any fixed number of moves, with no bound on their values, cannot eliminate the exceptional state. Whether it can arise from a full starting interval remains open.

## Eleven preceding entries at cap 50

Suppose an original row is about to visit $[1,25]$ for the first time. Its current entry and every unused number are at most 50. If the eleven entries immediately preceding the current one also lie in $[26,50]$, the entire row finishes. This finite calculation uses the same parity and greedy tests as above. An independent, reproducible Python enumeration establishes this larger bound. The Lean endgame theorems above cover the smaller caps. [Enumeration code](check_endgame_history.py)

There are 1,167,764 possible pairs $(c,S)$ at this crossing. Exactly 1,625 fail on forward replay. For each such pair enumerate earlier tips $d$ by the reverse-move test, then recurse from $(d,S\cup\{c\})$. Each recursion adds the old tip to the unused set, so an earlier tip cannot repeat. The counts below are numbers of distinct failing crossing states that admit at least one chain of the indicated length.

| Earlier entries in $[26,50]$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Failing states | 1,625 | 1,248 | 1,116 | 533 | 291 | 153 | 45 | 17 | 10 | 5 | 1 | 0 |

At depth ten the unique survivor has current entry 50 and unused set $[1,25]\cup\{26,31,32,37,38,43\}$. A compatible forward history ends with $28,45,44,27,34,49,48,41,42,47,50$. This establishes why ten bounded predecessors leave a local obstruction. The enumeration does not identify an ordinary start reaching that state.

## A single remaining upper number of arbitrary size

At the first entry into $[1,7]$, suppose exactly one number $u>7$ remains unused. The whole row finishes **if and only if at least two of $u+1,u+3,u+5,u+7$ are prime**. There is no restriction on the size of $u$.

Parity forces both the outlier and the current entry to be even. In detail, the remaining odd count minus the remaining even count in an ordinary row is $1-(x\bmod 2)$ at current entry $x$. Apply this to the full lower interval with $x$ removed and $u$ added. Thus $x$ is 2, 4 or 6. A complete ordinary row ends at an odd entry by the same parity identity with no remaining numbers. In a complete continuation $u$ therefore has both a predecessor and a successor. They are distinct odd lower neighbors, which proves necessity.

For sufficiency replace $u$ by a label 8 ordered above all seven lower labels. Assign its four possible neighbor edges according to the four primality tests. This preserves every greedy choice. For each of the sixteen edge assignments and each possible entry 2, 4 or 6, the kernel checks that the continuation finishes exactly when at least two edges are present. Lean also verifies that a successful run on the eight labels finishes the actual original row. [SingleOutlier.lean](SingleOutlier.lean)

There is a corresponding sufficient test at 50. Suppose just one upper entry $u>50$ remains when the row first reaches $[1,50]$. If the entry is 9, 11 or any odd integer from 17 through 49, and there are at least two primes in $[u+1,u+50]$, the row finishes. Here parity forces $u$ odd. To verify this test, first follow the walk on the lower interval alone. In every stated case it covers all 50 entries. The first lower neighbor $a$ of $u$ on this path would select $u$ in the original row. A second neighbor is still unused and the choice after $u$ is some remaining even number $b$. From $b$, only lower numbers remain. The finite check tries every even $a$ and every even $b$ still unused at that position and verifies full coverage in each branch. This argument works with any pattern of upper edges containing two or more neighbors. [Enumeration code](check_endgame_history.py)
