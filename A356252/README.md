# OEIS A356252 research results

Research stopped on 2026-12-05 and the [Left to Solve problem](https://lefttosolve.com/p/oeis-a356252) was released. The conjecture asks whether the minimum number of lines needed to draw \(n\) interior-disjoint pentagrams increases by at most two when one more pentagram is required, for every \(n>1\). The full conjecture and its \(n=24\) instance remain unresolved in this archive. The exact formal target is recorded by the [upstream statement PR](https://github.com/lefttosolve2/open-math-agents/pull/122475) and the [OEIS entry](https://oeis.org/A356252).

## Verified results

| Result | Entry point | Evidence |
| --- | --- | --- |
| A 21-line drawing of 24 pentagrams must use at least ten directions. The direct geometric proof excludes the nine-direction case. | [FiveRowMatchingExclusion.lean](entry-points/FiveRowMatchingExclusion.lean) | [Lean axiom audit](verification/FiveRowMatchingExclusion.log) |
| A 21-line drawing of 24 pentagrams cannot have exactly ten directions with a group of five parallel lines. | [TenFiveFourCaseExclusion.lean](entry-points/TenFiveFourCaseExclusion.lean) | [Lean axiom audit](verification/TenFiveFourCaseExclusion.log) and [160,631-step checkpoint](verification/four-case-checkpoint-396.log) |
| 24 pentagrams can be drawn on 23 lines, and 25 pentagrams can be drawn on 24 lines. | [24-pentagram Lean witness](entry-points/TwentyFourStarsTwentyThreeLines.lean) and [25-pentagram Lean witness](entry-points/TwentyFiveStarsTwentyFourLines.lean) | [Coordinate data](constructions/) |
| The \(n=24\) instance follows by excluding all drawings of 24 pentagrams on 21 lines. It also follows from a verified construction of 25 pentagrams on 23 lines, using the existing lower bound of 21 lines for 24 pentagrams. | [TwentyFourIncrement.lean](entry-points/TwentyFourIncrement.lean) | The file proves the required reduction and the equivalent pair of extremal values for failure at \(n=24\). |

The separate overlap-thirteen branch with two groups of three parallel lines has an executable LRAT check and all 40,586 required numbered geometry inputs checked individually. The end-to-end Lean exclusion was unfinished. [Numbered input audit](verification/focused-fast-pass15-audit.log) · [Executable LRAT check](verification/focused-sliced-lean-lrat.log)

The search for a 23-line drawing of 25 pentagrams stopped without a witness. A run of 2,954 exact single-line replacements found at most 24 disjoint pentagrams. A separate run found seven layouts in which all 25 selected shapes form pentagrams, with overlaps in every such layout. These checks cover the recorded search families. [Replacement log](verification/append-new-compatible-exact-replacement.log) · [25-shape search log](verification/single-use-frontier-sweep.log) · [Fixed-layout audit](verification/infinity-portfolio-audit.log)

## Source bundle

The archived Lean files include the transitive local imports of the five entry points and the formal statement. `IMPORT-ORDER.txt` lists the modules in dependency order, and `SOURCE-MANIFEST.tsv` records their hashes and original source paths. The bundled sources were collected from the checked local work. The archived logs record the original Lean checks. The bundle was checked for intact compression and source availability, and it has not been rebuilt from a fresh checkout.

The original environment used Lean **4.33.1** and the Mathlib packages pinned by [formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Use that separate environment, with the extracted directory on `LEAN_PATH`. Compile the local modules in the supplied order with `lake env lean -j 1 -o <path/to/module.olean> <path/to/module.lean>` from the pinned checkout. Existing verification targets at the repository root use their own toolchain.

Verify the published file hashes and extract the source bundle from this directory:

```sh
shasum -a 256 -c SHA256SUMS
mkdir -p lean-sources
if [ -f lean-sources.tar.zst ]; then
  zstd -dc lean-sources.tar.zst | tar -xf - -C lean-sources
else
  cat lean-sources.tar.zst.part-* | zstd -dc | tar -xf - -C lean-sources
fi
```

`five-parallel-lines-sat.tar.zst` contains the solver-independent DIMACS input and the sliced LRAT trace for the completed five-parallel-line branch. `entry-points/` contains readable copies of the theorem files, and `verification/` contains selected check and search logs. For the original problem and attribution, see the OEIS entry and the upstream statement above.

`double-triple-boolean-sat.tar.zst` preserves the independently checked Boolean input and LRAT certificate for the unfinished overlap-thirteen branch. Its geometric connection remains an open proof obligation in this archive.
