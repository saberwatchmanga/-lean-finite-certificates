# Circular sorting on 24 labels

**The circular sorting number for arbitrary transpositions on 24 labels is 21.**
Bastide, Bishnoi, Groenland, Gijswijt and Joshi give the bounds 20 and 21 and explicitly ask for the exact value. [Circular sorting, strong complete mappings and wreath product constructions, Section 7](https://arxiv.org/html/2510.18529)

Use labels 0 through 23, with arithmetic modulo 24. An arrangement is a permutation $p$. For each rotation $k$, let $p_k(x)=p(x)+k$. The distance of $p$ is the minimum, over $k$, of the number of arbitrary transpositions needed for $p_k$. The reference uses $x\mapsto p(x+k)$. The two conventions have the same transposition distances, since composing a permutation with a cyclic shift on either side gives conjugate permutations.

## Upper bound

If every $x-p(x)$ were distinct modulo 24, the sum of these residues would be $0+1+\cdots+23=276\equiv12\pmod{24}$. The same sum is zero modulo 24 because $p$ permutes the labels. Therefore some rotation fixes at least two labels. Keep those labels fixed and correct all but one of the other positions in at most 21 swaps. The last position is fixed by bijectivity.

## Lower bound

In one-line notation, the witness is

```text
10 12 9 14 21 0 22 2 17 11 13 16 3 4 8 5 20 15 6 19 1 18 23 7
```

The 24 shifted permutations have two cycles for even $k$ and three cycles for odd $k$, counting fixed points. The finite check in Lean follows each orbit for 23 steps after its initial point and verifies that its least label is in the recorded list of at most three representatives.

For any factorization of a permutation into $s$ transpositions, place an edge between the two labels of each transposition. The resulting graph has at least $24-s$ connected components, and the permutation preserves each component. Therefore each component contains at least one permutation cycle. Applied to every shift of the witness this gives $24-s\le3$, hence $s\ge21$. Together the two bounds determine the exact value. In particular, $t(23)=t(24)=21$. The general monotonicity question remains open.

## Lean verification

[CircularT24.lean](CircularT24.lean) uses bundled Std only. The final theorem is `CircularT24.t24`. Its first conjunct gives a sequence of at most 21 swaps for every permutation after a suitable shift. Its second conjunct proves that any uniform upper bound is at least 21. These statements are expressed directly in terms of lists of transpositions.

```sh
lean CircularT24.lean
```

The upper bound is the argument from the published bounds, with an explicit swap-factorization proof in Lean. The new lower-bound witness was found by completing a partial permutation near a candidate that failed at one shift. A second independently implemented traversal recovered the cycle decomposition. A bounded priority search located the open two-value interval and no prior settlement of the exact value.
