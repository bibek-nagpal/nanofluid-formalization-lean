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

## Layout
- `NanofluidFormal/Closures.lean` — Section 4 algebra (closure limits, orientation threshold).
- `NanofluidFormal/SensitivityBound.lean` — Proposition 1, Corollary 1 (flat and curved).
- `NanofluidFormal/AsymptoticComparison.lean` — Lemma 1 (asymptotic comparison).
- `NanofluidFormal/FarField.lean` — Propositions 6 and 7.
- `NanofluidFormal.lean` — root import file.
- `scripts/Audit.lean` — axiom audit of the headline theorems.
- `FORMALIZATION.md` — mathematical explanation of what is formalized (the deliverable).
