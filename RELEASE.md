# Release and submission checklist

Requirements were re-read on 2026-11-28 from these sources:
- **Palomar:** `PalomarRegistry/PalomarPolicy` (`CONTRIBUTING.md`, `docs/specification.md`),
  `palomar-registry.org/about` and `submit.palomar-registry.org/llms.txt`;
- **Lean Pool:** `Vilin97/lean-pool` (`README`, `CONTRIBUTING.md`, `.github/REVIEW_RULES.md`,
  `.github/CODE_QUALITY.md`, `candidates/CRITERIA.txt`, `candidates/provenance.md`,
  `python/lean_pool/quality.py` and the CI workflows);
- **Mathlib:** the contribution pages;
- **Reservoir:** the inclusion criteria.

**Status (2026-11-28).** The repository is public at
https://github.com/bibek-nagpal/nanofluid-formalization-lean (branch `main`). Its CI and the
Palomar preflight pass there. The Lean Pool compatibility build is on branch
`leanpool-v4.35.0-rc3`. Nothing has been submitted to Palomar, Lean Pool or any other registry;
each submission needs the maintainer's explicit approval.

## Decision on targets

| Target | Decision | Reason |
|---|---|---|
| Standalone GitHub repository | **published**: `bibek-nagpal/nanofluid-formalization-lean`, branch `main` | required by Palomar and Reservoir; the citable home of the formalization |
| Palomar | **ready**: the preflight with Palomar's own pipeline passed on the published commit | mechanical intake; AI-produced formalizations are accepted when declared |
| Lean Pool | **ready** on branch `leanpool-v4.35.0-rc3` (Lean Pool's pin `v4.35.0-rc3`, its lake options and linters) | mechanical content PR; `provenance: AI` is accepted |
| Reservoir | automatic once the public repository has ≥ 2 stars | no submission step |
| Mathlib | **not pursued** (maintainer's decision, 2026-11-28) | Mathlib's AI policy requires the PR author to write PR text and Zulip posts in their own words, discuss on Zulip, and justify every design decision without AI. The maintainer will not do this manual work. The `Upstream/` files stay here as part of the project |

## 1. Standalone repository

This directory is self-contained. `git subtree split --prefix=formalization` produced the local
branch `lean-standalone` of the monorepo. Its root is this directory, and its history is the
history of this directory.

Published on 2026-11-28 as `main` of https://github.com/bibek-nagpal/nanofluid-formalization-lean.
The companion research repository (paper, code, data) is
https://github.com/bibek-nagpal/nanofluid-boundary-layer-analysis.

| Requirement | Status |
|---|---|
| `LICENSE` (full Apache-2.0 text) at the root | met |
| `lean-toolchain` equals Mathlib's toolchain at the pinned revision (`v4.36.0`) | met |
| `lakefile.toml`, `lake-manifest.json`; all git dependencies pinned to 40-character SHAs on github.com | met (Mathlib and its dependencies, from `lake-manifest.json`) |
| No compiled artifacts outside `.lake/`; no submodules or LFS | met (`.gitignore` excludes `.lake/`, `scratch/`, `release/leanpool/`) |
| Size ≤ 500 MiB | met (well under 1 MiB of source) |
| CI | `.github/workflows/lean_action_ci.yml`: build, forbidden tokens, axiom audit, `leanchecker` |
| Citation | `CITATION.cff` |
| References to the companion repository | `README.md`, `FORMALIZATION.md` (the paper is `paper/main.tex` in [`nanofluid-boundary-layer-analysis`](https://github.com/bibek-nagpal/nanofluid-boundary-layer-analysis)) |

## 2. Palomar

| Requirement (CONTRIBUTING.md) | Status |
|---|---|
| Every `.lean` file uses the module system; ≤ 10,000 lines | met (largest file < 1,200 lines) |
| `Challenge.lean`: ≤ 1,000 lines and 100 KiB; imports only Lean core and Mathlib | met (about 170 lines; Mathlib-only imports) |
| `comparator.json`: only the keys `challenge_module`, `solution_module`, `theorem_names`, `permitted_axioms` (+ optional `definition_names`) | met |
| `permitted_axioms` ⊆ {`propext`, `Quot.sound`, `Classical.choice`} | met |
| Solution theorems depend on no `sorryAx`, `Lean.ofReduceBool` or custom axiom | met (`scripts/Audit.lean`, `Solution` section) |
| Lean kernel and NanoDa accept the exported proofs | Lean kernel: `leanchecker --fresh Solution` passed locally. NanoDa: not completed locally (the Mathlib export exceeds 8 GB RAM); Palomar's intake runs it |
| `formalization.yaml` v0.4: name, description, human authors and maintainers, SPDX licence, classification, automation, review status, sources | met. `review.status: agent-reviewed`, `automation.methods: agent`; source relationship `formalizes` |
| Informal account of every compared theorem, with mismatches, extra assumptions and scope limits | the `Challenge.lean` docstrings, `FORMALIZATION.md` (Faithfulness, Limitations) |
| Research-interest floor | a research paper's results on half-line boundary-value problems, Sturm–Liouville spectra and a parabolic start-up problem; see `CONTRIBUTIONS.md` |
| Submitter is a responsible author or maintainer | the maintainer (Bibek Nagpal) |

**Preflight.** `.github/workflows/palomar-preflight.yml` calls
`PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml`, pinned with `pipeline_commit`
to the same full commit `952cc3697b3f335c6cc0c21932e55ee92921dd35`, with `mode: full` and
`execution_profile: palomar-standard-v1`. The pipeline covers repository structure, metadata,
Comparator, the Lean kernel and NanoDa. It ran on every push to `main`; it passed on 2026-11-28
(run 46164124761, including "Fail the run when verification did not pass": success).

Remaining step (external; needs approval): submit at `submit.palomar-registry.org` with:
- repository `bibek-nagpal/nanofluid-formalization-lean`;
- the 40-character SHA of the `main` commit whose preflight passed;
- `comparator_config_path: comparator.json`;
- authorization relationship: responsible author or maintainer.

Registration is permanent. Palomar's agent-submission rules (`llms.txt`) require that the
maintainer confirm before an agent drives the `gh` intake.

A published paper or arXiv identifier is **not** required by Palomar; `sources` may cite the
manuscript in preparation.

## 3. Lean Pool

| Requirement | Status |
|---|---|
| Completed, sorry-free, ≥ 250 lines of own code, mathematics domain | met |
| Licence Apache-2.0 or MIT | met |
| Exact 4-line copyright header in every content file | met |
| No `set_option`, `nolint`, `#eval`/`#check`/`#print`, `sorry`, `axiom`, `unsafe`, `partial`, `opaque` in content files | met (the two `set_option maxHeartbeats` were removed on 2026-11-28 by splitting the proofs) |
| No proof body over 200 code lines | met (largest: 195) |
| Build with no warnings | met (`PROGRESS.md`, "Final audit") |
| Content layout `LeanPool/<Project>/`, entry module, generated `Imports.lean` | generated by `python scripts/make_leanpool_tree.py` into `release/leanpool/` |
| Card for `LeanPool/projects.yml` | `release/leanpool-card.yml` (`provenance: AI`, `status: verified`) |
| Card source has `arxiv`, `doi` or `url` | met (`url`: the public repository) |
| Builds against the pool's pinned Mathlib (`v4.35.0-rc3`) with its lake options and standard linter set | branch `leanpool-v4.35.0-rc3`; see `LEANPOOL.md` there |

The Mathlib linters (`runLinter`, `lint-style`) that Lean Pool's CI runs have not been run on the
generated tree.

## 4. Reservoir

Reservoir needs a public, non-fork GitHub repository with a root `lake-manifest.json`, an
OSI-approved licence and at least 2 stars. It then indexes the repository automatically. Nothing
to prepare.

## 5. Not pursued

- **Mathlib.** See the decision table. The candidates and their relation to Mathlib PRs are
  recorded in `UPSTREAM.md` in case the decision changes.
- **Other libraries.**
  - The Archive of Formal Proofs is for Isabelle and does not apply.
  - Google DeepMind's *formal-conjectures* collects open problems from the literature. The paper's
    two open problems (Cor. 2 for `S > 0`, Prop. 6 for `M > 0`) could be stated there once the
    paper is public. That repository also expects human-authored PRs.
