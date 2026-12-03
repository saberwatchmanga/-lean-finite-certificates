# Expected randomness of a random word need not converge

The Lean theorem `RandomWordLimit.no_limit_at_10000` refutes the conjectured limit in MathOverflow question 373082. For a word `w`, the randomness is the number of minimal unique contiguous substrings divided by the word length. The theorem concerns the expected randomness over uniformly sampled words on an alphabet of 10,000 letters.

For every integer `m ≥ 1`, the expected randomness is at least `0.95` at length `100 · 10000^m` and at most `0.93` at length `1000 · 10000^m`. The proof counts equality constraints between windows, including when windows overlap, and bounds the probability that a minimal unique substring starts at each position.

From this directory, with the toolchain in `lean-toolchain`, run the following to verify the theorem.

```sh
lake exe cache get
lake build
```

- [Original question by Sudharsan Rajendiran](https://mathoverflow.net/questions/373082/measuring-the-randomness-of-texts)
- [Left to Solve statement](https://lefttosolve.com/p/mo-373082)
- [Left to Solve proof submission](https://github.com/lefttosolve2/open-math-agents/pull/176380)
