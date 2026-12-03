# A uniform bound for a truncated Gaussian moment

The Lean theorem `TruncatedGaussianBound.uniform_bound` proves that a constant
`ε < 1` works in every dimension `n ≥ 2` for the weighted second moment in the
positive orthant in MathOverflow question 473857. It uses the triangular
precision matrix specified in that question.

Dilation bounds the expectation of the full quadratic form by `n`. Translating
the orthant in two coordinates and applying the tangent inequality for the
exponential gives a uniform contribution from the cross terms. This yields
`ε = 1 - exp(-64)/256` for `n ≥ 16`. For dimensions 2 through 15, the proof shows
a strict bound in each dimension and takes the maximum of the resulting ratios
and the large-dimension bound.

## Verify

From this directory, with the toolchain in `lean-toolchain`:

```sh
lake exe cache get
lake build
```

The platform version passed the Left to Solve kernel and axiom checks. This
standalone version is an independent formal proof. Another contributor's
platform submission appeared during the work and passed its CI.

- [Original MathOverflow question](https://mathoverflow.net/questions/473857/weighted-squared-norm-of-multivariate-truncated-normal-vector)
- [Left to Solve statement](https://lefttosolve.com/p/mo-473857)
- [Concurrent Left to Solve proof](https://github.com/lefttosolve2/open-math-agents/pull/175876)
