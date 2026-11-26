# Release checklist: public repository, Lean Pool, Palomar

Requirements were checked on 2026-11-26 against:
- the Palomar policy (`PalomarRegistry/PalomarPolicy`, `CONTRIBUTING.md` and
  `palomar-registry.org/about`);
- the Lean Pool repository (`Vilin97/lean-pool`: `README`, `CONTRIBUTING.md`,
  `.github/REVIEW_RULES.md`, `.github/CODE_QUALITY.md`) and the Lean Pool paper (arXiv
  2609.25199).

Several binding documents were **not** read in full:
- Palomar `docs/specification.md`, `submit.palomar-registry.org/llms.txt`, and sections 6 onward of
  `CONTRIBUTING.md`;
- Lean Pool `MOTIVATION.md`, `candidates/provenance.md`, and the CI workflow.

Re-check these before submitting. Nothing has been pushed, published or submitted.

## Status of this directory

| Requirement | Palomar | Lean Pool | Status here |
|---|---|---|---|
| No `sorry`/`admit`, axioms only `propext`, `Quot.sound`, `Classical.choice` | yes | yes | **met** (`scripts/Audit.lean`) |
| Every `.lean` file uses the module system (`module`, `public import`) | yes | yes | **met** (all tracked `.lean` files, including `scripts/Audit.lean`) |
| Lean toolchain equals Mathlib's toolchain | exactly | latest Mathlib preferred | **met** (`v4.36.0` / Mathlib `v4.36.0`) |
| Licence file with full text at repo root, SPDX id in metadata | yes (`LICENSE`, `project.license`) | Apache-2.0 or MIT | `LICENSE` (Apache-2.0) is in `formalization/`; see "Repository layout" |
| ≤ 10,000 lines per `.lean` file | yes | yes (code lines) | **met** (largest file < 800 lines) |
| Proof bodies ≤ 200 code lines | — | yes (heuristic) | to check; a few proofs in `PropTwoB.lean`, `FlatDecay.lean`, `SensitivityBound.lean` are long |
| No `set_option` in content files | — | yes | **not met**: `set_option maxHeartbeats` in `FlatDecay.lean` and `PropTwoB.lean` (two proofs to split) |
| No `#print`/`#check`/`#eval` in content files | — | yes | `scripts/Audit.lean` only (not content; exclude it from a Lean Pool PR) |
| `Challenge.lean` (Mathlib-only imports), `Solution.lean`, `comparator.json` | yes | — | **built**: `Solution` proves all six statements with standard axioms; statements and definitions are textually identical to `Challenge.lean`. Comparator and NanoDa were **not** run locally |
| Build with no warnings | — | yes (warnings rejected) | **not met**: about 10 linter warnings (unused `simp` arguments, unused variables) in `AsymptoticComparison`, `FarField`, `PressureElimination`, `PressureNonexistence`, `PropTwoB` |
| `formalization.yaml` (v0.4) | yes | — | **drafted**, fields to confirm |
| Project card in `LeanPool/projects.yml` | — | yes | **drafted** in `release/leanpool-card.yml` |
| Source with `arxiv`/`doi`/`url` | `sources` entry | required | **blocking**: the paper is not public yet |
| Humans only as authors, AI recorded as automation/provenance | yes | `provenance: AI` | see `AI_DISCLOSURE.md` |
| Submitter is a responsible author/maintainer | yes | — | the user (Bibek Nagpal) |

## Repository layout

Palomar needs the licence file at the **repository root**. This directory is inside a larger
repository whose root must not be modified by this formalization work. There are two options:
1. **Recommended:** publish `formalization/` as its own public GitHub repository, so that this
   directory becomes the repository root. Everything Palomar needs (`LICENSE`, `lean-toolchain`,
   `lakefile.toml`, `lake-manifest.json`, `formalization.yaml`, `Challenge.lean`,
   `Solution.lean`, `comparator.json`) is already here. `.gitignore` excludes `.lake/` and
   `scratch/`.
2. Keep the monorepo and select `formalization/` as the Palomar "project directory". The licence
   must then be added at the monorepo root, which is the user's decision.

## Steps that need the user's approval (not done)

1. Review `Challenge.lean` against the paper. Palomar's LLM check compares its statements with the
   informal account.
2. Fill in `classification` and confirm the description in `formalization.yaml`.
3. Make the paper public (arXiv) and add its identifier to `formalization.yaml` and the Lean Pool
   card. Lean Pool requires a source with `arxiv`, `doi` or `url`.
4. Create the public repository. Then submit to Palomar (web form at
   `submit.palomar-registry.org`, with `owner/name`, the 40-character commit SHA and
   `comparator.json`).
5. Lean Pool:
   - first remove the two `set_option maxHeartbeats` and check the 200-line proof limit;
   - then either open an issue proposing the repository, or open a content PR adding
     `LeanPool/NanofluidFormal/` and the card.
6. Mathlib: open the PR for `Upstream/Mathlib/Analysis/ODE/GlobalExistence.lean` (see
   `UPSTREAM.md`).

## Research-interest floor (Palomar) and eligibility (Lean Pool)

- **Palomar.** Palomar requires that the result could plausibly warrant a research paper, with an
  identifiable research audience. The formalized content is that of a research paper on ODE
  boundary-value problems in boundary-layer theory: selection of solutions, resonances, Hermite
  and Kummer functions, and Sturm–Liouville comparison. It includes results that strengthen the
  paper (`CONTRIBUTIONS.md`).
- **Lean Pool.** Lean Pool admits "serious complete formalizations of named known results". The
  paper's propositions qualify once the paper has a public identifier.
