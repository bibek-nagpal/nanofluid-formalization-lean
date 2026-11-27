# Lean formalization of the nanofluid reliability paper — project instructions

This directory is a self-contained Lean 4 / Mathlib project that formalizes theorems from
`../paper/main.tex`. **Never modify anything outside `formalization/`** (the paper, code, data
and figures are the original research materials).

## Environment (native Windows, chosen deliberately)
- Toolchain manager: elan, installed in `%USERPROFILE%\.elan` (add `~/.elan/bin` to `PATH` in
  Git Bash: `export PATH="$HOME/.elan/bin:$PATH"`).
- Lean `v4.36.0` (`lean-toolchain`), Mathlib tag `v4.36.0` (`lakefile.toml`, locked in
  `lake-manifest.json`).
- Native Windows rather than WSL: the repository lives on the Windows filesystem (WSL access to
  `/mnt/c` is slow), and elan, Lake and the Mathlib cache all support Windows.
- After a fresh clone: `lake exe cache get` (downloads prebuilt Mathlib .olean files), then
  `lake build`. Never build Mathlib from source.

## Commands
- Build everything: `lake build` (from `formalization/`).
- Check one file: `lake env lean NanofluidFormal/<File>.lean`.
- Audit: `lake env lean scripts/Audit.lean` prints the axioms of every headline theorem; the
  only acceptable axioms are `propext`, `Classical.choice`, `Quot.sound`.
- Grep for forbidden tokens before every commit:
  `grep -rnE "\bsorry\b|\badmit\b|^axiom|^\s*axiom " NanofluidFormal` must print nothing.

## Rules
1. No `sorry`, `admit`, `axiom`, `native_decide`, or `implemented_by` tricks in completed results.
2. Statements must be faithful to the paper. Hypotheses that the paper leaves implicit
   (positivity of physical parameters, regularity of solutions) may be made explicit, and each
   must be listed in `PROGRESS.md` under "Hypotheses made explicit". Never weaken a conclusion.
   If a formal statement is *more general* than the paper's, say so.
3. Each headline theorem carries a docstring citing the paper item (e.g. "Proposition 1").
4. Commit at meaningful checkpoints on branch `lean-formalization`; each commit must build.
5. Keep `PROGRESS.md` current: what is done, what is in progress, the next step, obstacles.
6. Every `.lean` file uses the module system (Palomar and Lean Pool require it): the Apache
   header (`Copyright (c) 2026 Bibek Nagpal …`), then `module`, `public import …`, a `/-! … -/`
   module docstring, and `@[expose] public section`. No `set_option` in library files.
7. `Challenge.lean` (Mathlib-only imports) and `Solution.lean` must stay in sync; adding a
   theorem there means updating `comparator.json`.

## Layout
- `NanofluidFormal/Closures.lean` — Section 4 algebra (closure limits, orientation threshold).
- `NanofluidFormal/SensitivityBound.lean` — core of Proposition 1 / Corollary 1 (abstract drift).
- `NanofluidFormal/SensitivityPaper.lean` — Prop. 1 / Cor. 1 stated for the paper's BVPs (flat, curved).
- `NanofluidFormal/AsymptoticComparison.lean` — Lemma 1 (asymptotic comparison).
- `NanofluidFormal/FarField.lean` — Propositions 6(a) and 7, asymptotic helpers.
- `NanofluidFormal/PressureNonexistence.lean` — Proposition 6(b).
- `NanofluidFormal/ModeBounds.lean` — Lemma 2 and Proposition 2(c).
- `NanofluidFormal/PropTwoB.lean` — Proposition 2(b).
- `NanofluidFormal/PropTwoFamily.lean`, `FlatDecay.lean` — Prop. 2 non-uniqueness, Prop. 2(a) decay.
- `NanofluidFormal/GlobalODE.lean` — global existence for Lipschitz / linear ODEs (infrastructure).
- `NanofluidFormal/PressureElimination.lean` — Observation 4.
- `NanofluidFormal/Digamma.lean` — real digamma function (infrastructure).
- `NanofluidFormal/ExactThreshold.lean` — Prop. 5(3).
- `NanofluidFormal/HermiteSelected.lean` — Hermite integral, derived closed form (Prop. 5(1), S = 0).
- `NanofluidFormal/SelectedUniqueness.lean`, `Truncation.lean` — Prop. 3(1),(2) for F = ξ, S = 0.
- `NanofluidFormal/ExactSelected.lean` — Prop. 5(2) / Cor. 2 at S = 0, from the closed form.
- `NanofluidFormal/SlowMode.lean` — `Drift` hypotheses; limit `lim (ξ+δ)^μ H` (slow mode).
- `NanofluidFormal/SelectedGeneral.lean` — `IsSol`, Wronskian, fast mode, Prop. 3 for general drift.
- `NanofluidFormal/FastMode.lean` — asymptotics of the fast mode (reduction of order).
- `NanofluidFormal/ShiftedSelected.lean` — `hermiteH`, Prop. 5(1) for every S, 0 ≤ μ < 2.
- `NanofluidFormal/CriticalValue.lean` — Prop. 5(2): positivity, first resonance μ = 2.
- `NanofluidFormal/HermiteAll.lean` — Hermite functions of every order; Prop. 5(1),(2) for every μ ≥ 0.
- `NanofluidFormal/StartupSpectral.lean` — Prop. 4, stationary part (L²_ρ eigenvalues, ground state).
- `NanofluidFormal/KummerBasis.lean` — Kummer function, Kummer's equation, Kummer basis (Prop. 2(a)).
- `NanofluidFormal/StartupEvolution.lean` — Prop. 4(1): spectral gap, energy decay of start-up solutions.
- `NanofluidFormal/GroundStateExistence.lean` — ground state by shooting; Prop. 4 for a general drift.
- `NanofluidFormal/StartupGrowth.lean` — Prop. 4(3): truncated ground state, growth for q > q₁.
- `NanofluidFormal/HeatKernel.lean` — heat kernel, Dirichlet problem on the half-line (general).
- `NanofluidFormal/StartupExplicit.lean` — Prop. 4 on the half-line for F = ξ: existence, rate, growth.
- `NanofluidFormal/StartupConstant.lean` — Remark 2 (constant drift): start-up converges to the fast mode.
- `NanofluidFormal/Uniqueness.lean` — uniqueness of the start-up solution (general drift); well-posedness for F = ξ.
- `NanofluidFormal/NuNumeric.lean`, `MuStarNumeric.lean` — Prop. 5 numerical values (Nu_* = 1.434; μ*), rigorous.
- `NanofluidFormal/Spectrum.lean` — Prop. 4: the spectrum (infinitely many simple eigenvalues, discrete), general drift.
- `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` — Palomar registration files.
- `README.md`, `RELEASE.md`, `AI_DISCLOSURE.md`, `LICENSE` (Apache-2.0), `release/` — release material.
- `Upstream/` — Mathlib-style contribution candidates (separate Lake library `Upstream`):
  `GlobalExistence.lean` (global ODE existence), `Sturm.lean` (Sturm comparison and separation,
  oscillation criteria), `SturmPicone.lean` (Sturm–Picone theorem, variable `P`), `Kneser.lean`
  (Kneser's oscillation theorem).
- `CONTRIBUTIONS.md`, `UPSTREAM.md` — strengthenings/new proofs; upstream status and checklist.
- `NanofluidFormal.lean` — root import file.
- `scripts/Audit.lean` — axiom audit of the headline theorems (add every new headline theorem).
- `FORMALIZATION.md` — mathematical explanation of what is formalized (the deliverable).
- `PROGRESS.md` — status table, next steps, and Mathlib v4.36 gotchas (read before editing proofs).

## Performance
`import Mathlib` is far too slow on this machine (>10 min); always use targeted imports.
Run `lake build <Module>` before checking a file that imports it with `lake env lean`.
