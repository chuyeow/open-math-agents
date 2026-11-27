# Shannon capacity of the seven-cycle

## Verified 700-coordinate lower bound

A modified version of Inan’s construction gives **Θ(C₇) ≥ 3.2588406089438499**, rounded down. Both constructions use 700 channel symbols. The new one carries about 4.57 more distinguishable messages per million. The exact count, construction and replay instructions are in the [700-coordinate certificate](bound-700/README.md).

## Exact question

`ExactCapacity.lean` defines a zero-error code through Mathlib's independence number for the graph on words. Distinct words are confusable if in every coordinate the symbols are equal or neighbors on the cycle. Only positive block lengths enter the rates.

`IsExactValue m c` takes a proposed real answer as input. It requires every finite-block rate to be at most c and every real number below c to be beaten by some block. The file proves this is exactly the least-upper-bound condition and proves uniqueness. `AnswersOddCycles` covers cycle sizes 7, 9, 11, … . The file also proves that every block rate is bounded by the alphabet size and that a candidate passes the specification exactly when it equals the supremum. All proofs compile without holes against Lean 4.33.1 and the project's pinned Mathlib. From its formal-conjectures checkout, run `lake env lean /absolute/path/to/ExactCapacity.lean`.

This is an answer specification. Turning it into “there exists a real number with this property” would allow the supremum itself as the witness and could earn a spurious solve. A numerical submission should supply a distinct explicit candidate and prove the two conditions for it. The public statement checker expects one theorem with one proof hole, and its existing explicit-answer registrations are for upstream declarations. This file is kept as a local specification for now.

## Six-removal search

For the published Polak–Schrijver 367-word code R in five positions, an improving single exchange must remove at least **seven** members of R. This extends the radius-five exclusion reported on the source problem page. It applies to this specific seed. A sequence of size-preserving changes can lead to a different seed.

To reproduce the exhaustive integer search:

```sh
python3 exchanges.py seed.txt 6
```

The seed was extracted from [merged PR 1100](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1100) and checked against the 327 core words and 40 additional words of [Polak and Schrijver](https://arxiv.org/abs/1808.07438).

### Why connected unions suffice

For an outside word x let N(x) be the set of seed words it conflicts with. The search counts every outside word. All have nonempty N(x). If a set of additions is profitable, the union of its masks has fewer elements than the number of additions. Discard any unnecessary removals. Split the chosen masks into components by overlap. Components have disjoint removals, so at least one component is profitable. Its additions remain mutually distinguishable.

Every component can be built starting with one mask and adjoining masks that overlap the current union. A step adding no new index can be omitted since future overlap is determined by the union. The search enumerates all such unions of at most six indices. For each union S, it collects every outside word with N(x) contained in S. It checks by exhaustive branching whether the pool contains |S|+1 distinguishable words. The pool-size shortcut excludes only pools too small to achieve this. There were 691,126 connected unions of size six and 77,569 of those pools were large enough to require the independence test. None contained seven distinguishable words. Counts for every smaller size are in `radius6.txt`.

[Earlier five-removal certificate](https://www.gokhanmergen.com/information-theory-problems/problems/shannon-capacity-c7.html)


## Higher-dimensional construction

We replayed [Tang’s pinned 680-coordinate certificate](https://github.com/gomyway/c9-shannon-c7-lower-bound-certificate/tree/b5d6c2c2c981f89f5c62f3db9d26dab045464f81) from the published base data. Its checker reconstructed the 349-digit code size and certified the lower bound 3.258838705444608. Tests of alternative terminal codes and combining rules produced no stronger bound in this run. The local exchange exclusion above concerns only the five-coordinate seed.

The exact seven-cycle capacity remains unknown.
