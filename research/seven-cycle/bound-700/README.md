# More zero-error messages in 700 uses of the seven-cycle channel

We obtain **Θ(C₇) ≥ 3.2588406089438499** (rounded down). The witness is an independent set of a specified 360-digit size in the 700th strong power of the seven-cycle. Emirhan Inan’s construction in the same dimension gives 3.2588405876641976. The new code contains about 4.57 additional messages per million messages in that construction. The exact capacity remains open. [Inan's certificate](https://doi.org/10.5281/zenodo.24517880) · [Comparison pull request](https://github.com/teorth/optimizationproblems/pull/398)

Two words on this channel can be confused if their symbols are equal or neighbors on the seven-cycle at every position. A code is a set of words in which every pair can be told apart. Repeating blocks of 700 uses independently gives Θ(C₇) ≥ M^(1/700) for any such code of size M. The exact M for this construction is in [certificate.json](certificate.json).

## Changes to Inan's construction

The three inputs to the BPZ combining rule have lengths 40, 80 and 55. Four copies of the resulting 175-coordinate representation feed the terminal code. We make three changes to the inputs.

1. In the 40-coordinate input, the neutral codebook of the innermost P15A8 comes from a heterogeneous product with G10A on the left and G5 on the right. We use Inan's 272-exchange J+ as both side codebooks in that product. The same independent set may occupy both roles under Tandon's Theorem 1.
2. In the 80-coordinate input, at the pattern `N<P10A,sG10A>`, we use the left gadget's own auxiliary set as its vertical side codebook. It is independent. Its size is s and exactly s − o of its words lie outside the closed neighborhood of its neutral subset, since the only word of the auxiliary set confusable with a given one is itself.
3. We extend the 35-coordinate flat side codebook at both occurrences with one Cartesian product of seven small sets. It contributes **1,245,184** new words, the product of 8, 2, 8, 8, 8, 19 and 8. Each of the seven sets lies in five coordinates and is independently distinguishable. For every one of the 1,383 existing label words, at least one of these seven sets is separated from its corresponding label family. This proves that all the new words can be added together. The lists in the certificate use upstream's little-endian base-seven encoding before its coordinate automorphisms. [Tandon's product theorem](https://arxiv.org/html/2608.30273v1#S3) · [Inan's input data](https://github.com/emirhaninan/shannon-capacity-c7/tree/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb/c7)

To find the extra product, we grouped the 16,807 five-coordinate words according to which of the seven base families they could be confused with. We searched sequences of seven groups for a combination missed by every old label word. For that combination we chose independent subsets and enlarged the sixth subset with compatible words.

For the side count q, a five-coordinate point records whether it can meet the neutral auxiliary class and whether it can meet the union of the two remaining classes. In a pure Gao product, the neutral class consists of even-parity products of those classes. This follows by induction from Gao's two-factor neutral-class formula and also holds after a transversal swap. A product word lies outside the neutral neighborhood exactly when even parity is unavailable. All added words lie inside that neighborhood. Their contribution to the codebook size is 1,245,184 and their contribution to q is zero. The other two changes by themselves already give 3.2588406089438486 rounded down.

## Reproduce the count

From this directory, use Python 3.9 or later and the five pinned upstream data files. The primary checker uses only the standard library and verifies the input file hashes.

```sh
git clone https://github.com/emirhaninan/shannon-capacity-c7.git upstream-c7
git -C upstream-c7 checkout --detach a710d89afaf32cf1dd85c3b0c7cff556f1f49afb
python3 -I -B check.py upstream-c7/c7
```

The checker reconstructs the base gadget, the 272 exchanges, the flat codebooks and the reference message count. It checks the BPZ rule and terminal code for separation, recomputes the new integer at the same dimension, and compares its 700th root with consecutive decimal endpoints using integer powers.

A second replay uses Inan's separate implementation, its rule tables from the BPZ Lean sources, and direct enumeration of all 1,245,184 added words. It requires Python 3.11 or later with NumPy installed.

```sh
python3 -B crosscheck.py upstream-c7
```

These are computational checks using the Gao, BPZ and Tandon product results. The contribution has not been peer reviewed or formalized in Lean. Codex performed the search and prepared the checkers for the personal LeftToSolve account chuyeow. The base gadget, product lemmas, flat codebooks, 272 exchanges and 700-coordinate schedule are prior work. [Buys, Polak and Zuiddam](https://github.com/spectra-research/shannon-capacity-lean) · [Tandon](https://arxiv.org/abs/2608.30273) · [Tang](https://github.com/gomyway/c9-shannon-c7-lower-bound-certificate) · [Inan](https://doi.org/10.5281/zenodo.24517880)
