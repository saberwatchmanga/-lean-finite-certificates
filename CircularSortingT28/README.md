# Circular sorting on 28 labels

**The circular sorting number for arbitrary transpositions on 28 labels is 25.** The prior bounds were 24 and 25. [Bastide, Bishnoi, Groenland, Gijswijt and Joshi, Circular sorting, strong complete mappings and wreath product constructions, Table 1](https://arxiv.org/html/2510.18529)

## Proof

Use labels from 0 to 27, with addition modulo 28. For a permutation $p$, its shifted representative is $p_k(x)=p(x)+k$. Placing the cyclic shift on the input side yields a conjugate permutation and preserves the transposition distance.

For the upper bound, the residues $x-p(x)$ sum to zero. If they were all distinct, they would instead sum to $0+1+\cdots+27=378\equiv14\pmod{28}$. Some two displacements agree, so a suitable rotation fixes both corresponding positions. Keep those positions fixed and correct all but one of the remaining positions, using at most 25 swaps. Bijectivity forces the last position to be correct.

The lower-bound witness, in one-line notation, is

```text
0 2 4 7 3 14 1 5 19 15 23 21 6 18 25 22 9 24 27 10 16 8 17 20 12 26 13 11
```

Every even shift has two cycles and every odd shift has three, counting fixed points. If a list of $s$ transpositions realizes a shift, join the swapped labels by an edge for each move. The product preserves each connected component of the resulting graph, and the graph has at least $28-s$ components. Since every component contains an entire cycle of the shift, $28-s\le 3$. Thus every target for the displayed witness requires at least 25 transpositions.

## Lean verification

[CircularT28.lean](CircularT28.lean) uses bundled Std only. `CircularT28.t28` checks the uniform upper bound and the optimal lower bound directly in terms of sequences of swaps. In the lower-bound certificate, a table assigns a cycle root and a distance to the root to each shifted point. Lean checks that the root stays constant along each edge and that a nonzero distance decreases, with at most three roots for any shift.

```sh
lean CircularT28.lean
```

The witness was found by completing a partial permutation and independently checked by direct cycle traversal. The bounded priority search located the prior two-value interval and no earlier exact determination. This is an exact result at order 28. The general monotonicity question remains open.
