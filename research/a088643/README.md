# A088643 proof research

The conjecture remains open in this work. For each positive start $n$, the row begins at $n$ and repeatedly takes the largest unused positive integer below $n$ whose sum with the current entry is prime. The repository asks whether its set of entries is exactly the integer interval from 1 through $n$. It does not prescribe the order of the entries or the last entry. See [OEIS A088643](https://oeis.org/A088643).

The [uniform bound on omissions](bounded-omissions.md) proves in a written argument that there is a single integer $K$ such that **every row visits every number above $K$ up to its start**. Its final entry is also at most $K$. The proof uses [two prime estimates](prime-discrepancy.md) and reproduces a bound on the unused upper entries at successively smaller heights. It gives no numerical value for $K$. Coverage of the remaining small numbers is open. The [shifted-interval proof](translated-intervals.md) bounds the departure from decreasing order at every position. With $j=n-i+1$, entry $i$ is within $O_\epsilon(j^{5/8+\epsilon})$ of $j$.

For every fixed fraction $0<\varepsilon<1$, all sufficiently large rows visit **every integer from $\lceil\varepsilon n\rceil$ to $n$**. The [proof for the upper part of the interval](macroscopic-coverage.md) uses the two estimates below. The threshold depends on the fraction.

The [linear coverage argument](linear-coverage.md) proves that some absolute constant $c>0$ works for every start. Each row visits at least $cn$ distinct entries. The argument combines two published prime estimates with a Lean-verified count of the choices in a greedy prefix.

The [upper interval argument](top-band.md) proves that for all sufficiently large starts, every one of the largest $\lfloor\eta n/\log n\rfloor$ entries is visited for some absolute $\eta>0$. This includes the entire opening interval reflected across the largest prime below $2n$. Lean checks the greedy argument under a finite prime-pair estimate. The written proof derives the estimate from Green and Tao’s theorem.

## What Lean proves

- [Certified4095.lean](Certified4095.lean) proves the repository's coverage statement for **every start from 1 through 4,095**. The kernel checks all 8,192 prime bits by trial division and checks each greedy row. [FastRows.lean](FastRows.lean) proves the arithmetic implementation agrees on successful runs with the original finite checker. The earlier certificate through 1,023 remains an input to the endgame proof.
- [CrossingGate.lean](CrossingGate.lean) proves that immediately before the first move into 1 through 25, a current entry and all unused entries at most **42** guarantee completion for any original start. At cap 43 exactly one local state can fail. It requires a preceding entry of at least 50. See the [endgame calculation](endgame.md) and the [restrictions on reasoning backward](reverse-extensions.md).
- [SingleOutlier.lean](SingleOutlier.lean) proves an endgame with no upper bound on the one remaining outlier. At first entry into 1 through 7, two prime-sum neighbors in that interval guarantee completion. The [endgame notes](endgame.md) give the corresponding test at 50.
- `FirstCut.original_iff_no_cut` characterizes full coverage by a connectivity property of the unused prime-sum graph after each move. `EndpointMatching.lean` bounds how many unused candidates a row can skip by using the distinct successors it actually chooses.
- `NeighborBudget.original_of_first_neighbor_budgets` reduces the universal statement to two counts. For a proposed missing number (v), stop just before the first smaller entry that makes a prime sum with (v), or at the end if there is none. If (v) is still unused, count the possible larger replacements of its parity. Having fewer replacements than smaller prime-sum neighbors forces (v) to occur once 1 is known to occur. The second count, or primality of (v+1), handles 1 itself. The bounds still need a proof for every reachable prefix. `ReflectedHoles.lean` proves a bound for a band of unvisited numbers when part of the lower interval is still fresh.
- `PrimeSupply.lean` proves that every value `v ≥ 512` has at least `floor(sqrt(2v)/2)` distinct smaller prime-sum neighbors. An explicit count using the small primes gives a stronger bound. Reflecting the primes about the final entry proves that every row of start `n ≥ 1024` visits at least `1 + floor(sqrt(2 floor(n/2))/2)` different entries. These are unconditional Lean proofs. `RecordBudget.original_of_descent_time` uses the stronger estimate to replace the large-value counting hypothesis by a lower bound on how many entries occur before the first entry below `v`. The small-value hypothesis still concerns all possible starts.
- `DescentObstruction.prime_gap_from_slow` proves that the square-root descent-time hypothesis would imply `q - p ≤ 2 floor(sqrt(p))` for all consecutive primes with `q ≥ 1,048,579`. This implies Andrica’s inequality in that range. The implication concerns this particular proposed route. See [the research discussion of Andrica’s conjecture](https://archive.mpim-bonn.mpg.de/id/eprint/5072/1/mpim-preprint_2024-14.pdf).
- `LogSupply.original_of_descent_time` replaces the square-root bound with a weaker descent-time hypothesis by extracting a prime count of order `v/log(v)` directly from the central binomial coefficient. `LogSupply.row_size` gives an unconditional lower bound of order `n/log(n)` on the number of distinct row entries. `UpperTail.cover_tail` proves that once a sufficiently long lower interval is covered, coverage of the remaining upper interval follows. `RecordGaps.two_moves_from_record` proves that after two moves from a record low to a still lower number, the two sums are consecutive primes.
- In `RankedHoles.rank_bound`, Fable’s ranked counting argument applies to every threshold throughout a row segment. Sources that have a surviving neighbor above a given height spend distinct higher slots. `ResidueHoles.segment_bound` sharpens this count when the surviving numbers have a common residue. Reflections from different prime residue classes then produce disjoint lower neighborhoods.
- `StablePairs.original_of_repairs` gives a different route. Repeatedly pair the largest remaining number with its largest prime-sum neighbor. Two specific sets derived from the row admit complete pairings initially. The next step preserves them if taking 1 finishes the row and a certain double deletion still allows a complete pairing. Deleting two mutually preferred neighbors already works for every set.
- `PairRepair.lean`, `OnePair.lean` and `TwoPairs.lean` establish when deletions from a whole interval preserve the pairing. Assuming Nagura's prime-gap estimate, every even interval starting at 1 survives deletion of any one odd and one even entry. It also survives deletion of up to two of each parity if the numbers removed exceed 5. For a whole interval from 2 to an odd endpoint the corresponding bound is 8. The deletions must be balanced. Nagura's estimate is an explicit hypothesis in the Lean statements. See [Nagura's original paper](https://www.jstage.jst.go.jp/article/pjab1945/28/4/28_4_177/_article).
- `Vacancies.lean` proves that deleting a single vertex from a completely paired set leaves exactly one unmatched number in the canonical scan. If deleting either of two vertices separately leaves distinct unmatched numbers whose sum is prime, deleting both preserves a perfect pairing. `SmallVacancy.lean` identifies the unmatched number as 1 on the even-tip side whenever 1 is unused and the waiting set is paired. `Crossing.lean` gives a sufficient repair test partway through the scan, which can also apply if the final two unmatched numbers have composite sum.
- `LeastPartner.least_partner` identifies the unmatched number after a deletion. It is exactly the smallest number whose additional removal restores the complete pairing. The proof follows the changed matching along edges in priority order. `IntervalVacancies.lean` applies this to intact even intervals and proves that, after one previously removed balanced pair above the protected floor, any additional high deletion leaves its vacancy at most 9 for the even interval or 12 for the odd interval, assuming Nagura’s bound.
- `BandProjection.unused_projection` proves an exact simplification at every actual prefix, independently of Nagura. Let `p` be the largest prime below `2n`. For the canonical pairing of the unused set, all entries at least `p-n` can be discarded except for the possible reflected partner of the current tip. When the tip lies below the band, the opening pairing also projects exactly onto the lower part. The lower part still depends on the row’s earlier moves. `ReflectedOmission.upper_band_covered` proves that covering everything below the band suffices whenever `2n-p ≤ 4(C-1)`, with `C` the number of primes strictly between `n` and `2n`. This uses the missing reflected partner of the least omitted value.
- [FourGap.lean](FourGap.lean) proves two sweeps leave at most two upper entries unused when the three largest prime sums are $p,p-4,p-6$. The [exact restart conditions](four-gap.md) give identical smaller-row continuations. For example, starts 5,595 and 5,596 both continue as row 5,578.
- `WindowSplice.lean`, `Meeting397072.lean` and `ReversedDetour.lean` prove families of exact restarts and shared row suffixes. For instance, rows 397072 and 397064 reach the same tip and unused set after 110 and 102 moves respectively.

The universal reductions use the type of the repository's `OMA.S_oeis_a088643.main`. They do not use its unfinished proof. The bounded theorem and the reductions can be checked with the scripts below.

## Separate computational checks

| Check | Completed range |
| --- | --- |
| Greedy row coverage, reusing only exact states | Every start through 100,000,000 |
| First-neighbor counts in the Lean reduction | Every start through 10,000,000 |
| Square-root descent-time and replacement bounds for skipped values of 512 and above | Every start through 10,000,000, smallest observed strict margin 7 |
| Canonical pairings along reachable rows | Every start through 1,000,000 |
| Independent full traversal without state reuse | 275, 397072, 1250266, 1962083, 9703795, 48044793 and 100000000 |

The coverage run explicitly evaluated 99,175,815,289 moves. A restart needs the same tip and the same unused set. Near matches do not qualify. The independent traversal constructs its prime sieve separately and checks that each entry is used only once. These are finite computational results.

## Reproduction

Use the repository's pinned Lean 4.33.1 project with the compiled A088643 statement module. The supporting lemmas are in [Progress.lean](Progress.lean). Run these commands from the root of this branch.

```sh
bash research/a088643/check.sh /path/to/formal-conjectures research/a088643/Progress.lean
c++ -O3 -std=c++17 research/a088643/verify_rows.cpp -o /tmp/a088643-rows
/tmp/a088643-rows 100000000
/tmp/a088643-rows 10000000 --lower-neighbors
/tmp/a088643-rows 1000000 --pairings
/tmp/a088643-rows 10000000 --prime-reserve
c++ -O3 -std=c++17 research/a088643/direct_check.cpp -o /tmp/a088643-direct
/tmp/a088643-direct 275 397072 1250266 1962083 9703795 48044793 100000000
```
