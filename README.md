# Cubic Bent Counting: Lean companion

Author: John Tripodo

This repository supports *Counting vanishing second-derivative subspaces of cubic bent functions* (Hexagon submission 2612.05545). It contains the substantive Lean sources, not a wrapper around a private repository.

## Checked endpoints

- `CubicANFWitness.acceptedWiresEquiv`: accepted bit strings are in bijection with the subspaces of the specified dimension on which all second differences vanish.
- `CubicQuerySerialization.graphAnswer_from_half_serialized_count`: for nonempty finite simple graphs, one count on the explicit half-dimensional query yields the independent-set count using the graph's order and isolate count.

The paper's full FP/#P result, bit-runtime analysis, bentness and exact degree three, empty-graph case, and the stronger decoding from the answer alone are written proofs, not these Lean endpoints. The two deliberate placeholders are in the statement-only `Challenge.lean`; `Solution.lean` imports the actual proofs.

## Reproduce

Lean 4.36.0; Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake --wfail build
lake env lean Verify.lean
```

The two compared declarations use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Comparator configuration is `comparator.json`. A protected Comparator pass was recorded for the preceding exact archive before Lean module headers were migrated; it is not a pass for this export and not a registry acceptance.

AI assisted mathematical exploration, formalization, testing and writing. See `formalization.yaml`. The Lean source is Apache-2.0; the manuscript license is separate.
