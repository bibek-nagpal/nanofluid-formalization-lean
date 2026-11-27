# NanofluidFormal

A Lean 4 / Mathlib formalization of the mathematical results of *Reliability of particle-shape
rankings in nanofluid boundary-layer models* (`../paper/main.tex`).

The formalization covers:
- the sensitivity bound (Prop. 1, Cor. 1);
- the mode structure and non-uniqueness of the far-field problem (Prop. 2);
- the selected problem and its truncations, for a general drift (Prop. 3);
- the start-up selection (Prop. 4):
  - the spectrum for a general drift (infinitely many simple eigenvalues, no finite
    accumulation, positive ground state);
  - positivity and sign change;
  - uniqueness of the start-up solution for every drift;
  - for `F = ξ`, existence, convergence in `C¹` and `L²_ρ(0, ∞)` at the sharp rate, and growth;
  - for a general drift, convergence and growth of every classical solution on truncated domains;
- the exact selected solution for every order (Prop. 5), with Hermite functions of every real
  order, the Kummer basis, and rigorous enclosures of the numerical values stated in the paper;
- Remark 2 (constant drift);
- the far-field non-existence results (Props. 6, 7);
- the closure and pressure-elimination observations.

All proofs are complete: no `sorry`, `admit`, `axiom` or `native_decide`. The headline theorems
depend only on `propext`, `Classical.choice` and `Quot.sound` (`scripts/Audit.lean`).

## Build

On machines with < 16 GB RAM a parallel build can fail with "failed to read file …olean"; build
module by module instead (see `PROGRESS.md`). Requires [elan](https://github.com/leanprover/elan). The toolchain (Lean `v4.36.0`) and Mathlib
(`v4.36.0`) are pinned in `lean-toolchain` and `lake-manifest.json`.

```
lake exe cache get                 # prebuilt Mathlib
lake build                         # the library NanofluidFormal (default target)
lake build Upstream Solution       # the Mathlib candidate and the Palomar solution
lake env lean scripts/Audit.lean   # axioms of every headline theorem
```

## Documentation

| File | Content |
|---|---|
| `FORMALIZATION.md` | what is formalized, theorem by theorem; faithfulness to the paper; limitations |
| `CONTRIBUTIONS.md` | weakened hypotheses, strengthened conclusions, new proofs, literature issues |
| `UPSTREAM.md` | Mathlib contribution candidates and their status |
| `RELEASE.md` | checklist for public release, Lean Pool and Palomar |
| `AI_DISCLOSURE.md` | how the code was produced (AI agent under human direction) and review status |
| `PROGRESS.md` | status table and development log |

## License

Apache License 2.0 (`LICENSE`). Copyright 2026 Bibek Nagpal.
