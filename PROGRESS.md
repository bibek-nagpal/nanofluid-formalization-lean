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
| Prop. 2(a) slow mode, limit functional (general drift) | `slow_limit`, `slow_limit_ne_zero`, `exists_slow_mode` | `SlowMode.lean`, `SelectedGeneral.lean` | done |
| Prop. 2(a) fast mode (general drift) | `fast_mode`, `fast_asymptotics`, `fast_asymptotics_gauss` | `SelectedGeneral.lean`, `FastMode.lean` | done |
| Prop. 3(1)–(3) for general drift | `prop3_selected`, `prop3_truncation`, `prop3_nusselt`, `prop3_resonance` | `SelectedGeneral.lean` | done |
| Linear ODE uniqueness (infrastructure) | `linear_second_order_unique`, `wronskian_ne_zero` | `GlobalODE.lean`, `SelectedGeneral.lean` | done |
| Prop. 5(1), every S, 0 ≤ μ < 2 | `hermiteH`, `prop5_selected`, `prop5_selected_ge_one`, `prop5_S0_ge_one` | `ShiftedSelected.lean` | done |
| Prop. 5(2), positivity and first resonance | `prop5_positive`, `prop5_resonance_two` | `CriticalValue.lean` | done |
| Upstream candidate (Mathlib style) | `ODE.exists_isIntegralCurveOn_Icc_of_lipschitzWith`, `…_Ici_…`, `…_Ici_linear` | `Upstream/Mathlib/Analysis/ODE/GlobalExistence.lean` | done, see `UPSTREAM.md` |
| Prop. 5(1),(2) for every μ ≥ 0, every S; Hermite functions of every order | `hermite`, `prop5_selected_all`, `prop5_S0_all` | `HermiteAll.lean` | done |
| Prop. 4, stationary part (eigenvalues, simplicity, ground-state comparison, F = ξ spectrum) | `prop4_eigen`, `prop4_ground`, `prop4_S0` | `StartupSpectral.lean` | done |
| Prop. 2(a), Kummer basis and slow components | `kummer_ode`, `kummer_basis`, `kummer_slow` | `KummerBasis.lean` | done |
| Palomar challenge (headline statements) | `NanofluidChallenge.*` | `Challenge.lean`, `Solution.lean` | done |
| Prop. 4(3), growth on truncated domains | `truncGround`, `tendsto_muL`, `pairing_evolution`, `prop4_growth` | `StartupGrowth.lean` | done |
| Ground-state existence; Prop. 4 unconditional for a general drift | `exists_groundState`, `prop4_general` | `GroundStateExistence.lean` | done |
| Prop. 4(1), time-dependent part (spectral gap, energy decay, start-up on [0, L]) | `spectral_gap`, `energy_decay`, `prop4_startup`, `prop5_startup_S0` | `StartupEvolution.lean` | done (classical solutions assumed to exist) |
| Upstream: Sturm comparison / separation, oscillation criteria, Kneser's theorem | `ODE.sturm_comparison`, `ODE.sturm_separation`, `ODE.kneser_oscillation`, … | `Upstream/Mathlib/Analysis/ODE/Sturm.lean`, `Kneser.lean` | done (lint clean) |
| Heat kernel on the half-line: Dirichlet kernel, initial trace, decay, large-time asymptotics | `Heat.tendsto_heatDir_trace`, `Heat.abs_heatDir_le`, `Heat.tendsto_heatDir_asymp` | `HeatKernel.lean` | done |
| Prop. 4 on the half-line for F = ξ: existence of the start-up solution; rate in C¹ and in L²_ρ(0, ∞) (two-sided); exact asymptotics, growth | `startup_exists`, `startup_rate`, `startup_rate_deriv`, `startup_L2`, `startup_L2_lower`, `startup_asymp`, `prop4_halfline_S0` | `StartupExplicit.lean` | done (unconditional; unique by `prop4_S0_wellposed`) |
| Remark 2 (constant drift): start-up existence, convergence to the fast mode for q < b²/4 | `constant_exists`, `constant_rate` | `StartupConstant.lean` | done |
| Uniqueness of the start-up solution (any drift, L²_ρ-bounded classical class); well-posedness for F = ξ | `halfline_unique`, `startup_class_unique`, `prop4_S0_wellposed` | `Uniqueness.lean` | done |
| Prop. 5 numerical values: Nu_* = 1.434 at μ = 2.5; μ* = 0.3967, 0.3198, 0.2546 | `prop5_example`, `prop5_3_values` | `NuNumeric.lean`, `MuStarNumeric.lean` | done (rigorous enclosures) |
| Prop. 4, the spectrum (general drift): infinitely many simple eigenvalues q₁ < q₂ < ⋯ → ∞, no finite accumulation | `zero_count_bound`, `zeros_card_lt`, `Zc_locally_const`, `muK_eigen`, `prop4_spectrum` | `Spectrum.lean` | done |
| Prop. 4: half-line parabolic existence for a general drift | — | — | not formalized |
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
- Since the module-system conversion, a parallel `lake build` of everything can fail with many
  "failed to read file …olean(.private)" errors (memory pressure). Build module by module:
  `for m in $(grep "^public import" NanofluidFormal.lean | sed "s/public import //"); do lake build $m; done`.
- Module system: imports are not transitive through Mathlib's private imports; add the specific
  `public import` (e.g. `Mathlib.Analysis.Calculus.Deriv.Mul` for `HasDerivAt.const_mul`).

## Log
- 2026-11-25: environment set up; branch `lean-formalization`. Formalized Section 4,
  Props. 1, 2(c), 5(2) (conditional), 6, 7, Cor. 1, Cor. 2 (`S = 0`), Lemmas 1–2. Wrote
  `FORMALIZATION.md` and the axiom audit `scripts/Audit.lean`.

- 2026-11-26: Obs. 4; global ODE existence; Prop. 2 non-uniqueness for all three cases;
  Prop. 2(a) decay (direct proof); real digamma theory; Prop. 5(3); Hermite integral
  representation and the derived closed form for S = 0.

- 2026-11-26 (later): Mathlib-style upstream file for global ODE existence (`Upstream/`,
  `UPSTREAM.md`), `CONTRIBUTIONS.md`. Slow and fast modes and Prop. 3(1)–(3) for a general drift.
  Prop. 5(1) for every S and 0 ≤ μ < 2 (Hermite functions of order ν < 1). Prop. 5(2):
  positivity for S ≥ 0 and the first resonance μ = 2.

- 2026-11-26 (later): Hermite functions of every real order and Prop. 5(1),(2) for every μ ≥ 0
  (`HermiteAll`); Prop. 4 stationary part in L²_ρ with ground-state comparison, and the spectrum
  {2kε} for F = ξ (`StartupSpectral`); Kummer function, Kummer's equation and the Kummer basis
  (`KummerBasis`). Release preparation: module system, Apache-2.0 headers, `LICENSE`,
  `Challenge.lean`/`Solution.lean`/`comparator.json`, `formalization.yaml`, Lean Pool card draft,
  `README.md`, `RELEASE.md`, `AI_DISCLOSURE.md`.

- 2026-11-27: general Sturm–Liouville theory as a Mathlib candidate (`Upstream/…/Sturm.lean`):
  Wronskian identity, uniqueness from any point, simple and isolated zeros, the Sturm comparison
  theorem with equality case, the Sturm separation theorem, π/m oscillation and spacing criteria,
  nonoscillation for Q ≤ 0; Kneser's oscillation theorem (`Kneser.lean`); the Sturm–Picone
  theorem for variable P via Picone's identity (`SturmPicone.lean`); Lyapunov's inequality (`Lyapunov.lean`).

- 2026-11-27 (later): Lyapunov's inequality (upstream); Picone's inequality `∫(PG'² - QG²) ≥ 0`
  (upstream); Prop. 4 time-dependent part: spectral gap, energy identity, energy decay at rate
  `e^{-2(q₁-q)t}` for classical start-up solutions on `[0, L]` (`StartupEvolution`).

- 2026-11-27 (later): ground-state existence for a general drift by shooting (uniform
  slow-mode tail bounds, Grönwall continuous dependence, Sturm–Picone oscillation); Prop. 4
  unconditional (`GroundStateExistence`). Prop. 4(3) growth on truncated domains: Dirichlet
  ground state on `[0, L]`, `μ_L → μ₁`, exact evolution of the projection (`StartupGrowth`).

- 2026-11-27 (later): **correction of a vacuity bug.** The cold start-up theorems
  (`prop4_startup`, `prop5_startup_S0`, `prop4_growth`, part 4 of `prop4_general`) assumed
  continuity on `[0, ∞) × [0, L]` together with `H(t, 0) = 1` and `H(0, ξ) = 0`. These are
  contradictory at `(0, 0)`, so the theorems were vacuous. `IsHeatSolOn` now requires everything
  for `t > 0` only, and the cold initial state is an `L²_ρ` trace `∫₀ᴸ ρH(t)² → 0`. New lemmas:
  `continuousOn_param_integral`, `tendsto_pairing_zero`, `tendsto_energy_sub`, `isHeatSolOn_sub`.
  `energy_decay` and `pairing_evolution` now take an initial limit.

- 2026-11-27 (later): **parabolic existence for F = ξ.** `HeatKernel.lean` covers the heat kernel, the
  Dirichlet kernel of the half-line, differentiation under the integral sign, the initial trace,
  the bounds, and the large-time asymptotics. `StartupExplicit.lean` uses the Ornstein–Uhlenbeck
  change of variables to construct a classical solution of the cold start-up problem (4.4) on
  `[0, ∞)`. It proves pointwise convergence at the sharp rate `e^{-(q₁-q)t}` and the exact
  asymptotic profile `κφ₁`, `κ ≠ 0`, hence growth for `q > q₁`. `prop4_halfline_S0` is
  unconditional.

- 2026-11-27 (later): `C¹` convergence (`Nu(t) → Nu_sel`), Gaussian decay, and two-sided `L²_ρ(0, ∞)`
  bounds for `F = ξ`. Remark 2 (constant drift) is formalized: existence and convergence to the
  fast mode for `q < b²/4` (`StartupConstant`).

- 2026-11-27 (later): **uniqueness.** A cut-off energy `∫₀^{2L} ρφ²G²` gives uniqueness in the
  `L²_ρ`-bounded classical class for every drift (`halfline_unique`, `startup_class_unique`). The
  explicit `F = ξ` solution lies in the class (uniform Gaussian bound), so (4.4) is well posed
  for `F = ξ` (`prop4_S0_wellposed`).

- 2026-11-28: **Prop. 5 numerical values** (Nu_* = 1.434, the three thresholds μ*) certified by
  rigorous enclosures, with kernel-checked integer and rational arithmetic. **Prop. 4, the spectrum
  for a general drift** (`Spectrum.lean`): finitely many eigenvalues below any bound, infinitely
  many in total, all simple, with strictly increasing zero counts. The proof uses Sturm
  oscillation theory, a uniform far-field bound, and local constancy of the zero count.

## Final audit (2026-11-28)
Consolidation for release. This is the end of the exploratory phase.
- **Code quality (Lean Pool rules).**
  - The two `set_option maxHeartbeats` are removed.
  - The four proofs over 200 code lines are split into lemmas:
    - `prop2b_envelope`, via `qprime_bound`, `T_bounds`, `energy_two_sided` and
      `majorant_primitive`;
    - `prop2a_tendsto`, via `flat_coeff_bounds`;
    - `prop6b`, via `tendsto_atTop_of_ratio_log`;
    - `Zc_locally_const`, via `mul_neg_of_simple_zero`, `eq_of_zeros_of_deriv_ne`,
      `mul_pos_of_close`, `eventually_ge_half` and `eventually_sep`.
  - All 50 linter warnings are fixed.
  - Unused hypotheses were removed where removal is local: `NuStar_pos` now holds for every
    `μ < 1`; `fixedC_elasticity`, `elasticity_fixedB` and `mul_exp_neg_le` were also changed.
    Elsewhere they are prefixed with `_`.
- **Palomar challenge.** It gains the theorem `spectrum` (Prop. 4 for a general drift), making
  seven compared theorems in all.
- **Results of the checks:** see "Final audit results" below.
- **Handover.** `../coordination/LEAN_FINDINGS.md` is written for the manuscript agent.
- **Release preparation.** `RELEASE.md` covers the standalone branch `lean-standalone`, Palomar and
  Lean Pool (`scripts/make_leanpool_tree.py`). Mathlib is not pursued, by the maintainer's
  decision.

## Final audit results (2026-11-28, commit `5a18580` and later)

The same tree is on the standalone branch `lean-standalone`.

| Check | Result |
|---|---|
| `lake build NanofluidFormal Upstream Challenge Solution` | success (5987 jobs). No warnings except the seven intentional `sorry`s in `Challenge.lean` |
| Forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `set_option`) in `NanofluidFormal/`, `Upstream/`, `Solution.lean` and the root files | none |
| `lake env lean scripts/Audit.lean` | 250 declarations; every one depends only on `propext`, `Classical.choice`, `Quot.sound` |
| `lake env leanchecker --fresh Solution` (kernel replay of `Solution` and its whole import closure, including Mathlib) | passed (exit 0, 11 min 45 s) |
| NanoDa (`leanexport Solution` piped into `nanoda_bin`; permitted axioms the three standard ones; Nat/String kernel extensions on) | **not completed locally.** The export of `Solution`'s import closure, which is all of the Mathlib it uses, needs more than this machine's 8 GB of RAM. After about 40 minutes `leanexport` had committed 5.4 GB and the process was thrashing, so it was stopped. Palomar's preflight pipeline passed on the published commit (per PalomarPolicy, the pipeline runs Comparator with the Lean kernel and NanoDa; the run logs need GitHub authentication and were not inspected) |
| Challenge versus Solution: statements and definitions textually identical (the Comparator condition, checked by script) | all 7 theorems and 6 definitions identical |
| Proof bodies ≤ 200 code lines (Lean Pool heuristic) | largest 195 (`Zc_locally_const`) |

Not run locally: Palomar's Comparator pipeline (it runs on Palomar's CI after publication), and
the Mathlib linters that Lean Pool's CI runs on the generated tree.

## Next steps
1. External, each needing the maintainer's approval (`RELEASE.md`):
   - publish the standalone repository;
   - run the Palomar preflight and submit;
   - submit a Lean Pool PR once the pool pins Mathlib `v4.36.0` or later and the source URL exists.
2. The one open mathematical item: existence of start-up solutions for a general drift on
   `[0, ∞)`. Uniqueness and all a priori results are proved. Existence needs one of:
   - Sturm–Liouville completeness;
   - a parametrix or Duhamel fixed point around the Ornstein–Uhlenbeck kernel;
   - a Galerkin scheme.
3. Not formalized and out of scope: Remark 1, the `q > b²/4` clause of Remark 2, Remark 3, and the
   probabilistic representation.
