# Circular sorting on 32 labels

The maximum number of arbitrary swaps needed to sort 32 labels around a circle is **29**. The previously published interval was 28 to 29. [Bastide, Bishnoi, Groenland, Gijswijt and Joshi, Table 1](https://arxiv.org/html/2510.18529)

## Proof

Identify the labels with the residues modulo 32. A shifted permutation has the form $p_k(x)=p(x)+k$. Shifting on the input side instead gives a conjugate permutation, which has the same swap distance.

For the upper bound, the displacements $x-p(x)$ sum to zero modulo 32. The 32 distinct residues would sum to $496\equiv16\pmod{32}$, so two displacements agree. That common shift fixes both positions. Correct all but one of the remaining 30 positions, using at most 29 transpositions. The last position is forced by bijectivity.

For the lower bound take this permutation, written as $p(0),\ldots,p(31)$.

```text
4 13 19 26 23 30 8 1 7 14 16 25 20 29 3 10
12 5 27 18 31 22 0 9 15 6 24 17 28 21 11 2
```

Each even shift has two cycles and each odd shift has three, counting fixed points. The [witness data](witness.json) lists the cycle lengths for all 32 shifts. Starting from the identity, each transposition changes the number of cycles by one. A permutation with at most three cycles on 32 letters takes at least 29 transpositions to realize. This applies to every shift of the displayed witness.

The witness is a binary affine map with two exchanges of inputs. Identify $x$ with its five binary digits $x_i$. Let

$$
A(x)=4\mathbin{\oplus}\bigoplus_{i:x_i=1} c_i,
\qquad (c_0,c_1,c_2,c_3,c_4)=(9,23,19,3,8).
$$

Then $p=A\circ(6\;22)(7\;23)$, where $\oplus$ is bitwise XOR. The output shifts $p_k$ still use ordinary addition modulo 32.

## Lean certificate

`CircularT32.t32` proves the upper and lower bounds in terms of actual sequences of swaps. The certificate gives each point of each shift a cycle root and a distance to that root. Lean checks all 1,024 root and distance entries and checks that no shift has more than three roots. The proof uses Lean's bundled Std library.

```sh
lean CircularT32.lean
```

[Lean source](CircularT32.lean) · [Verification record](verification.json)
