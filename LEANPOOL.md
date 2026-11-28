# Lean Pool compatibility branch

This branch, `leanpool-v4.35.0-rc3`, is the Lean Pool–ready form of the formalization. The
verified primary project is on branch `main` (Lean `v4.36.0`, Mathlib `v4.36.0`). That branch is
the version Palomar registers, and its Palomar preflight passed. This branch exists only because
Lean Pool currently builds every project against its own pin.

## What differs from `main`

| | `main` | this branch |
|---|---|---|
| Toolchain | `leanprover/lean4:v4.36.0` | `leanprover/lean4:v4.35.0-rc3` (Lean Pool's `lean-toolchain`, 2026-11-28) |
| Mathlib | `v4.36.0` | `v4.35.0-rc3`, commit `c55e6e786f49471c72fbddbec5415808896aec1e` (Lean Pool's `lake-manifest.json`) |
| Lake options | project defaults | Lean Pool's `[leanOptions]`, including `weak.linter.mathlibStandardSet = true` and `maxSynthPendingDepth = 3` |
| Layout | `NanofluidFormal/`, `Upstream/` | `LeanPool/NanofluidFormal/**`, entry module `LeanPool/NanofluidFormal.lean`, generated `LeanPool/NanofluidFormal/Imports.lean` |
| Palomar files | `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` | removed (not part of a Lean Pool PR) |

The tree was generated from `main` with `python scripts/make_leanpool_tree.py`. Module names
change as follows:
- `NanofluidFormal.X` becomes `LeanPool.NanofluidFormal.X`;
- `Upstream.Mathlib.Analysis.ODE.X` becomes `LeanPool.NanofluidFormal.Upstream.X`.

Declaration names are unchanged. Afterwards, these edits were made by hand:
- **Mathlib `v4.35.0-rc3` API differences (proof-only, statements unchanged):**
  - `div_div_div_cancel_left₀` is named `div_div_div_cancel_left'` (`Closures.lean`);
  - `eNorm_eq_zero` is named `enorm_eq_zero` (`StartupSpectral.lean`);
  - a `NeBot` instance needs an explicit filter type (`StartupSpectral.deriv_nonneg_of_zero`);
  - `field_simp` needs the side condition `2 - μ₀ ≠ 0` stated (`FlatDecay.lean`).
- **Mathlib standard linter set:**
  - type ascriptions `(0:ℝ)` are written `(0 : ℝ)`;
  - lines are wrapped at 100 characters;
  - `show` is replaced by `change` where it changes the goal;
  - one multi-goal tactic line became a term;
  - docstrings were added to four auxiliary definitions (`runLinter`'s `docBlame`).

## Verification on this branch (2026-11-29, local, Windows)

| Check (as in Lean Pool's CI and `quality.py`) | Result |
|---|---|
| `lake build LeanPool` on `v4.35.0-rc3` with Lean Pool's `[leanOptions]` (Mathlib standard linter set) | success, **0 warnings** |
| No `sorry`/`admit`/`axiom`/`native_decide`/`set_option`/`nolint`/`#eval`/`#check`/`#print` in content | met |
| Axioms (`lake env lean scripts/AuditLeanPool.lean`) | 243 declarations; only `propext`, `Classical.choice`, `Quot.sound` |
| Kernel replay `lake env leanchecker --fresh LeanPool` | passed |
| Proof bodies ≤ 200 code lines | met (largest 196) |
| Exact 4-line copyright header in every content file | met |
| `lake exe runLinter LeanPool` (Mathlib linters, 703 declarations, 15 linters) | passed, after adding 4 missing docstrings |
| `lake exe lint-style LeanPool` | crashed locally while loading the Lake workspace (a Windows tool issue, not a lint finding); runs in this branch's CI |
| `python -m lean_pool.validation_cache lint/quality` | not run (Lean Pool repository tools; run inside a fork, step 5 below) |

## Making the Lean Pool content PR (not done; needs the maintainer's go-ahead)

Lean Pool's `content-pr-guard` allows a content PR to touch only `LeanPool.lean`,
`LeanPool/**/*.lean` and `LeanPool/projects.yml`.
1. Fork `Vilin97/lean-pool` and branch from its `main`.
2. Copy `LeanPool/NanofluidFormal.lean` and the directory `LeanPool/NanofluidFormal/` from this
   branch.
3. Run `lake exe mk_all --module`. It regenerates `LeanPool/NanofluidFormal/Imports.lean` and
   adds `public import LeanPool.NanofluidFormal.Imports` to `LeanPool.lean`.
4. Append the card `release/leanpool-card.yml` to `LeanPool/projects.yml`, with `source.commit`
   set to the commit of this branch.
5. Run `python -m lean_pool.validation_cache quality --repo ..` and
   `lake exe lint-style LeanPool` locally, as Lean Pool's CI does. The project-card docstring
   check may then require running the pool's `--write-project-cards`.
6. Open the PR, describing the AI provenance (`provenance: AI`, see `AI_DISCLOSURE.md`).

If Lean Pool has moved its pin by the time of submission, rebuild this branch at the new pin, or
regenerate it from `main` if the new pin is `v4.36.0` or later.
