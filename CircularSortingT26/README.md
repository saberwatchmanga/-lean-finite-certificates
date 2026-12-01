# Circular sorting on 26 labels

**The circular sorting number for arbitrary transpositions on 26 labels is 23.** Table 1 in the prior work gives the interval $[22,23]$. [Bastide, Bishnoi, Groenland, Gijswijt and Joshi, Circular sorting, strong complete mappings and wreath product constructions](https://arxiv.org/html/2510.18529)

Use labels from 0 to 25 and add modulo 26. For a permutation $p$, rotation $k$ gives the relative permutation $p_k(x)=p(x)+k$. Composing a rotation on the input side gives a conjugate permutation, so the two conventions give the same arbitrary-transposition distance.

## Proof

If all the residues $x-p(x)$ were distinct, their sum would be $0+\cdots+25=325\equiv13\pmod{26}$. Since $p$ is a permutation, their sum is 0 modulo 26. Thus some rotation fixes at least two labels. Keep these fixed and correct all but one of the remaining labels in at most 23 transpositions. The last label is correct by bijectivity.

The lower-bound witness, in one-line notation, is

```text
10 7 16 11 15 17 5 2 13 20 6 0 19 4 18 12 8 24 21 14 3 22 9 23 25 1
```

The 26 shifted permutations have two cycles for even $k$ and three for odd $k$, including fixed points. To see why this supplies a lower bound, take any sequence of $s$ transpositions whose product is a shifted permutation. Join the two swapped labels by an edge for each move. Each move decreases the number of connected components by at most one, and the product preserves each component. The components therefore contain entire cycles of the shifted permutation. It follows that $26-s\le3$, so $s\ge23$. This determines the exact value of $t(26)$ and, together with the prior value $t(25)=22$, determines the comparison at this consecutive pair of orders.

## Lean verification

[CircularT26.lean](CircularT26.lean) uses bundled Std. The final theorem `CircularT26.t26` gives both the uniform upper bound and its optimality. The proof encodes the swap graph by tracking component labels, with at most one eliminated representative per move. Lean checks every orbit of every shift of the witness against its list of at most three representatives.

```sh
lean CircularT26.lean
```

The witness was found by completing a partially specified permutation. A second implementation independently recovered the 26 cycle decompositions. The bounded literature search found the previously stated interval and no prior exact value.
