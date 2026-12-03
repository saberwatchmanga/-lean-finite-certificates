# A uniform gap in a Bergman-space ratio

Let `h` be a nonzero holomorphic function on the unit disk with `h(0) = 0`
and finite integral of `|h|²`. Lean verifies that the ratio in MathOverflow
506221 is at most `1 - 1/4608`, so its supremum is strictly less than 1.
The proof obtains an area estimate with constant 16 by differentiating the
Schwarz integral, averaging the Poisson kernel, and integrating in the radial
variable. It applies the estimate to `h²` and uses the zero mean of `h²`.

The MathOverflow question is by user67184. The Left to Solve statement was
formalized by @willtucker42. The harmonic-conjugation approach was also
recorded by @willtucker42 and @wesleyfei1. The proof here gives a Lean
derivation of the area estimate and the final strict gap.

[Original question](https://mathoverflow.net/questions/506221) ·
[Left to Solve](https://lefttosolve.com/p/mo-506221) ·
[Hardy–Littlewood estimate, Sobolewski's proof](https://bc.umcs.pl/Content/22039/PDF/czas4050_62_2008_15.pdf)

To check the proof, use the pinned Lean toolchain from this directory.

```sh
lake exe cache get
lake build
```

The final theorem is `OMA.disproof`. Its axiom audit reports `propext`,
`Classical.choice`, and `Quot.sound`.
