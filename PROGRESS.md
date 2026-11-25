# Progress log

## Status summary (all entries marked "done" build with no `sorry` and standard axioms only)
| Paper item | Lean declaration | File | Status |
|---|---|---|---|
| Obs. 1 (printed closure limit, homogeneity, first-order ratio) | `printed_closure_limit`, `corrected_closure_limit`, `murshedSphere_homogeneous`, `printed_over_corrected_hasDerivAt` | `Closures.lean` | done |
| Obs. 2 (zero layer thickness; ratio 2.24) | `murshedSphere_dilute`, `murshedSphere_dilute_h0`, `dilute_h0_eq_maxwell_iff`, `dilute_ratio_value` | `Closures.lean` | done |
| Obs. 3 (cylindrical closure) | `murshedCylinder_h0_g1`, `murshedCylinder_dilute_h0` | `Closures.lean` | done |
| Eq. (4.2) orientation threshold, `t = 0`, `t = 1/3`, value 0.085 | `cylCoeff_lt_sphCoeff_iff`, `cylCoeff_eq_sphCoeff_iff`, `aligned_below_sphere`, `isotropic_above_sphere`, `threshold_value` | `Closures.lean` | done |
| Coated-sphere remarks, counterexample 2.53 / 1.75 | `maxwellCoatedSphere_g1`, `coatedSphereEquiv_h0`, `coated_counterexample` | `Closures.lean` | done |
| Prop. 1, flat (BVP → quadrature, elasticity, bounds) | `prop1_flat_nusselt`, `prop1_flat` | `SensitivityPaper.lean` (core in `SensitivityBound.lean`) | done |
| Prop. 1, curved sheet | `prop1_curved_nusselt`, `prop1_curved` | `SensitivityPaper.lean` | done |
| Cor. 1 (flat, curved) | `cor1_flat`, `cor1_curved` | `SensitivityPaper.lean` | done |
| Lemma 1 (asymptotic comparison) | `asym_comparison` | `AsymptoticComparison.lean` | done |
| Prop. 6(a) | `prop6a` | `FarField.lean` | done |
| Prop. 6(b) | `prop6b` | `PressureNonexistence.lean` | done |
| Prop. 7, flat and finite κ | `prop7_flat`, `prop7_curved` | `FarField.lean` | done |
| Lemma 2 (growth bound) | `growth_bound` | `ModeBounds.lean` | done |
| Prop. 2(c) (decay of every solution, curved stagnation) | `prop2c` | `ModeBounds.lean` | done |
| Prop. 5(2) sign structure, Cor. 2 at `S = 0` (from the closed form) | `NuStar_pos`, `NuStar_neg`, `NuStar_tendsto_one`, `NuStar_hasDerivAt_fixedC`, `fixedC_sign`, `fixedC_elasticity`, `Q_zero_pos` | `ExactSelected.lean` | done (conditional on the closed form) |
| Prop. 2(b) (envelope, `e^{-Ψ}` bounds, algebraic case, decay) | `prop2b_envelope`, `prop2b_psi_bound`, `prop2b_algebraic`, `prop2b_tendsto` | `PropTwoB.lean` | done |
| Prop. 2 non-uniqueness corollary | — | — | needs global linear-ODE existence on `[0,∞)` |
| Obs. 4 (pressure elimination) | — | — | optional (symbolic identity) |
| Props. 2(a), 3, 4, 5(1),(3), Cor. 2 for `S > 0` | — | — | out of scope (see FORMALIZATION.md) |

## Hypotheses made explicit or weakened
See the table in `FORMALIZATION.md` ("Faithfulness"). In summary: physical positivity
(`A₅Pr > 0`, `A₆ > 0`, `D > 0`) made explicit; `B ≥ 0` (Prop. 7) and `F'' → 0` (Prop. 6(b))
dropped as unnecessary; regularity weakened in Lemma 1, Lemma 2, Prop. 1 and Prop. 2(c).

## Environment notes and gotchas (Mathlib v4.36.0)
- Native Windows, elan 4.4.0, Lean v4.36.0, Mathlib v4.36.0 (cache: 9117 files).
- `import Mathlib` takes >10 min on this 7.7 GB machine, so every file uses **targeted imports**.
  A single file takes 1–4 min with `lake env lean`; `lake build` of everything takes about 5 min.
- Before `lake env lean` on a file that imports project modules, run `lake build <Module>`.
- `HasDerivAt.add/sub/mul/neg` return `Pi` forms (`f + g`); use the `@[to_fun]` variants
  `fun_add/fun_sub/fun_mul/fun_neg` when the lambda shape matters. If `HasDerivAt.add` is "unknown",
  import `Mathlib.Analysis.Calculus.Deriv.Add`.
- `simpa using h` on `HasDerivAt` unfolds to `HasFDerivAtFilter`; use `.congr_deriv`,
  `convert … using 1`, or type ascriptions instead.
- `field_simp` sometimes cannot use hypotheses like `r + 2*g ≠ 0` once it has normalised them;
  fall back to `rw [div_add_div …, div_eq_div_iff …]; ring` or `linear_combination`.
- `rw [abs_mul]` can see through `set` definitions; give explicit arguments.
- Occasional transient "failed to read file …olean" errors (Defender locking); just rerun.

## Log
- 2026-11-25: environment set up; branch `lean-formalization`. Formalized Section 4,
  Props. 1, 2(c), 5(2) (conditional), 6, 7, Cor. 1, Cor. 2 (`S = 0`), Lemmas 1–2. Wrote
  `FORMALIZATION.md` and the axiom audit `scripts/Audit.lean`.

## Next steps
1. Prop. 2(b) done (2026-11-25).
2. Optionally Obs. 4 (pressure elimination) as an identity of derivatives.
3. Global existence for linear second-order ODEs on `[0,∞)` (gluing Picard–Lindelöf steps of
   uniform length), giving the non-uniqueness conclusion of Prop. 2.
