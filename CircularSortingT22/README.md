# Circular sorting on 22 labels

**The circular sorting number for arbitrary transpositions on 22 labels is 19.** The prior bounds were 18 and 19. [Bastide, Bishnoi, Groenland, Gijswijt and Joshi, Circular sorting, strong complete mappings and wreath product constructions, Table 1](https://arxiv.org/html/2510.18529)

## Proof

Use labels from 0 to 21, with addition modulo 22. For a permutation $p$, its shifted representative is $p_k(x)=p(x)+k$. Placing the cyclic shift on the input side yields a conjugate permutation and preserves the transposition distance.

For the upper bound, the residues $x-p(x)$ sum to zero. If they were all distinct, they would instead sum to $0+1+\cdots+21=231\equiv11\pmod{22}$. Some two displacements agree, so a suitable rotation fixes both corresponding positions. Keep those positions fixed and correct all but one of the remaining positions, using at most 19 swaps. Bijectivity forces the last position to be correct.

The lower-bound witness, in one-line notation, is

```text
2 16 11 4 10 5 9 18 19 8 13 20 17 7 12 3 6 21 1 14 15 0
```

Every even shift has two cycles and every odd shift has three, counting fixed points. If a list of $s$ transpositions realizes a shift, join the swapped labels by an edge for each move. The product preserves each connected component of the resulting graph, and the graph has at least $22-s$ components. Since every component contains an entire cycle of the shift, $22-s\le 3$. Thus every target for the displayed witness requires at least 19 transpositions.

## Lean verification

[CircularT22.lean](CircularT22.lean) uses bundled Std only. `CircularT22.t22` checks the uniform upper bound and the optimal lower bound directly in terms of sequences of swaps. In the lower-bound certificate, a table assigns a cycle root and a distance to the root to each shifted point. Lean checks that the root stays constant along each edge and that a nonzero distance decreases, with at most three roots for any shift.

```sh
lean CircularT22.lean
```

The witness was found by completing a partial permutation and independently checked by direct cycle traversal. A coauthor of the prior work identified order 22 as the smallest unresolved case. The search for priority evidence located the published interval and no earlier exact determination. [Anurag Bishnoi, Circular Sorting](https://anuragbishnoi.wordpress.com/2025/11/04/circular-sorting/) This is an exact result at order 22. The general monotonicity question remains open.
