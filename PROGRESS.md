# Progress log

## Status summary (all entries marked "done" build with no `sorry` and standard axioms only)
| Paper item | Lean declaration(s) | File | Status |
|---|---|---|---|
| Obs. 1–3, Eq. (4.2), coated-sphere remarks | `printed_closure_limit`, `murshedSphere_dilute`, `cylCoeff_lt_sphCoeff_iff`, … | `Closures.lean` | done |
| Prop. 1, Cor. 1 (flat, curved) | `prop1_flat_nusselt`, `prop1_flat`, `cor1_flat`, `prop1_curved_nusselt`, `prop1_curved`, `cor1_curved` | `SensitivityPaper.lean` | done |
| Lemma 1 | `asym_comparison` | `AsymptoticComparison.lean` | done |
| Lemma 2, Prop. 2(c) | `growth_bound`, `prop2c`, `prop2c_tendsto` | `ModeBounds.lean`, `PropTwoFamily.lean` | done |
| Prop. 2(b) | `prop2b_envelope`, `prop2b_psi_bound`, `prop2b_algebraic`, `prop2b_tendsto` | `PropTwoB.lean` | done |
| Prop. 2(a), decay | `prop2a_tendsto` (+ `decay_forced`, `tendsto_zero_of_diff_ineq`) | `FlatDecay.lean` | done |
| Prop. 2, non-uniqueness (all cases) | `prop2a_family`, `prop2b_family`, `prop2c_family` | `FlatDecay.lean`, `PropTwoFamily.lean` | done |
| Global ODE existence (infrastructure) | `exists_hasDerivWithinAt_Icc`, `exists_hasDerivWithinAt_Ici`, `exists_linear_second_order` | `GlobalODE.lean` | done |
| Obs. 4 | `pressure_elimination`, `printed_inconsistent` | `PressureElimination.lean` | done |
| Prop. 5(1), S = 0, 0 ≤ μ < 1 (closed form derived) | `hermite_ode`, `selected_solution` | `HermiteSelected.lean` | done (uniqueness of the selected solution not proved) |
| Prop. 5(2), Cor. 2 at S = 0 | `NuStar_pos`, `NuStar_neg`, `NuStar_tendsto_one`, `fixedC_sign`, … | `ExactSelected.lean` | done (for the closed form) |
| Real digamma (infrastructure) | `psi_add_one`, `psi_monotoneOn`, `psi_continuousOn`, `tendsto_halfShift_sum`, `halfShift_strictAntiOn` | `Digamma.lean` | done |
| Prop. 5(3) | `elasticity_fixedB`, `gfun_strictMonoOn`, `exists_unique_threshold`, `reversal_threshold` | `ExactThreshold.lean` | done (numerical μ* values not formalized) |
| Props. 6, 7 | `prop6a`, `prop6b`, `prop7_flat`, `prop7_curved` | `FarField.lean`, `PressureNonexistence.lean` | done |
| Prop. 3(1),(2) for F = ξ, S = 0, μ < 1 | `selected_problem`, `truncation_converges` | `SelectedUniqueness.lean`, `Truncation.lean` | done |
| Prop. 2(a) mode asymptotics, Prop. 3 for general F, Prop. 3(3) | — | — | next targets |
| Prop. 4 | — | — | out of reach (spectral theory) |
| Cor. 2 for S > 0; Prop. 6 existence for M > 0 | — | — | open problems (no proof in the paper) |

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

- 2026-11-26: Obs. 4; global ODE existence; Prop. 2 non-uniqueness for all three cases;
  Prop. 2(a) decay (direct proof); real digamma theory; Prop. 5(3); Hermite integral
  representation and the derived closed form for S = 0.

## Next steps
1. (Done 2026-11-26: uniqueness of the selected solution and truncation convergence for F = ξ.)
   Plan: the Wronskian `W = H G' - H'G` satisfies `W' = -εξW`, so `(G/H)' = G'(0)e^{-εξ²/2}/H²`.
   Two-sided bounds `c z^{μ-1} ≤ K(z) ≤ Γ(1-μ)(2z)^{μ-1}` (elementary: `K(z) ≥ e^{-3}∫₀^{1/z} t^{-μ}`,
   and `K(z) ≤ ∫ t^{-μ}e^{-2tz}`) then give `|G| ≳ ξ^{-μ}` unless `G'(0) = 0`.
2. Construct the slow and fast modes for general `F = ξ + δ + r` (Levinson-type contraction), giving
   Prop. 2(a) asymptotics and Prop. 3.
3. Extend the Hermite integral beyond `μ < 1` via the recurrence `H_{ν+1} = 2zH_ν - H_ν'`.
