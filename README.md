# NanofluidFormal

A Lean 4 / Mathlib formalization of the mathematical results of the paper *Reliability of
particle-shape rankings in nanofluid boundary-layer models: conductivity sensitivity, internal
heating and far-field consistency* (B. Nagpal). The paper, its numerical code and computed data are in the
companion research repository [`nanofluid-boundary-layer-analysis`](https://github.com/bibek-nagpal/nanofluid-boundary-layer-analysis); the paper source is
`paper/main.tex` there. This repository is [`nanofluid-formalization-lean`](https://github.com/bibek-nagpal/nanofluid-formalization-lean).

The paper studies energy equations of the form `H'' + εF(ξ)H' + qH = 0` on `[0, ∞)`, which arise in
nanofluid boundary layers with a heat source proportional to the temperature excess. It also
studies the associated start-up problem `H_t = H'' + εFH' + qH`. The formalization covers:

| Paper | Content | Main declarations |
|---|---|---|
| Prop. 1, Cor. 1 | sensitivity bound `0 < ∂ln Nu/∂ln k < k/(k + Ra)` | `Sensitivity.prop1_flat`, `prop1_curved`, `cor1_flat` |
| Prop. 2 | slow and fast modes; every solution decays, so `H(∞) = 0` does not determine `H` | `Modes.prop2b_envelope`, `FlatDecay.prop2a_tendsto`, `SelectedGeneral.fast_mode` |
| Prop. 3 | the selected problem; convergence of truncations | `SelectedGeneral.prop3_selected`, `prop3_truncation` |
| Prop. 4 | spectrum: infinitely many simple Dirichlet eigenvalues `q₁ < q₂ < ⋯ → ∞`; positivity below `q₁`, sign change above | `Spectrum.prop4_spectrum`, `GroundStateExistence.prop4_general` |
| Prop. 4, `F = ξ` | start-up problem well posed; sharp rate `e^{-(q₁-q)t}`; exact limit profile | `Uniqueness.prop4_S0_wellposed`, `StartupExplicit.startup_asymp` |
| Prop. 5 | exact selected solution via Hermite functions of every real order; reversal threshold; certified numerical values | `HermiteAll.prop5_selected_all`, `ExactThreshold.reversal_threshold`, `NuNumeric.prop5_example`, `MuStarNumeric.prop5_3_values` |
| Props. 6, 7 | far-field non-existence results | `FarField.prop6a`, `PressureNonexistence.prop6b`, `FarField.prop7_curved` |
| §4, Obs. 4 | closure limits, orientation criterion, pressure elimination | `Closures.*`, `Elimination.printed_inconsistent` |

Several results are proved under weaker hypotheses than in the paper, or with stronger
conclusions; `CONTRIBUTIONS.md` lists them. What is not formalized, and why, is in
`FORMALIZATION.md` ("Limitations").

`Upstream/` contains general results on second-order linear ODEs, written in Mathlib style
(namespace `ODE`). They are independent of the nanofluid application:
- global existence for time-dependent Lipschitz and linear systems;
- the Sturm comparison and separation theorems;
- the Sturm–Picone theorem and Picone's inequality;
- Kneser's oscillation theorem and Lyapunov's inequality.

## Trust

- There is no `sorry`, `admit`, added `axiom`, `native_decide` or `implemented_by` in the library.
  `Challenge.lean` contains `sorry` by design: it is the statement file compared against
  `Solution.lean` by Palomar's Comparator.
- Every headline theorem depends only on `propext`, `Classical.choice` and `Quot.sound`
  (`scripts/Audit.lean`).
- The build has no warnings, and the environment replays in `leanchecker`. The independent
  NanoDa kernel could not be run locally (insufficient RAM). Palomar's preflight pipeline, which
  according to Palomar's documentation includes NanoDa, passed on this repository.
  See `PROGRESS.md`, "Final audit results".
- The Lean code was written by an AI agent (Claude Code, Anthropic) under the direction of the
  author. The kernel certifies the proofs. Each statement was audited against the paper, theorem
  by theorem; the audit and every deviation from the paper's hypotheses are in `FORMALIZATION.md`
  ("Faithfulness", "Manuscript audit"). No separate external review has been carried out; see
  `AI_DISCLOSURE.md`.

## Build

Requires [elan](https://github.com/leanprover/elan). The toolchain (Lean `v4.36.0`) and Mathlib
(`v4.36.0`) are pinned in `lean-toolchain` and `lake-manifest.json`.

```
lake exe cache get                          # prebuilt Mathlib
lake build                                  # the library NanofluidFormal (default target)
lake build Upstream Challenge Solution      # ODE library, Palomar statement and solution files
lake env lean scripts/Audit.lean            # axioms of every headline theorem
lake env leanchecker --fresh NanofluidFormal  # kernel replay
```

On machines with less than 16 GB RAM, a parallel build can stop with "failed to read file …";
running `lake build` again continues from where it stopped.

## Documentation

| File | Content |
|---|---|
| `FORMALIZATION.md` | what is formalized, theorem by theorem; faithfulness to the paper; limitations; manuscript audit |
| `CONTRIBUTIONS.md` | weakened hypotheses, strengthened conclusions, new proofs, literature issues |
| `UPSTREAM.md` | the general-purpose ODE files and their relation to Mathlib |
| `RELEASE.md` | release and submission checklist (Palomar, Lean Pool, Reservoir) |
| `AI_DISCLOSURE.md` | how the code was produced, and its review status |
| `PROGRESS.md` | status table, final audit and development log |

## Citation

See `CITATION.cff`.

## License

Apache License 2.0 (`LICENSE`). Copyright 2026 Bibek Nagpal.
