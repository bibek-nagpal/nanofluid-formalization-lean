# AI-use disclosure

## Who did what

- **Mathematics being formalized.** The results come from the paper (`paper/main.tex` in the companion research repository [`nanofluid-boundary-layer-analysis`](https://github.com/bibek-nagpal/nanofluid-boundary-layer-analysis))
  (*Reliability of particle-shape rankings in nanofluid boundary-layer models*). Its author list
  is still a placeholder in `main.tex`. The paper's draft AI statement says that it, too, was
  prepared with AI assistance under the author's direction.
- **Lean code.** Essentially all Lean code in this directory was written by an AI system:
  Anthropic's Claude (Claude Code agent; models of the Claude Opus family). It worked under the
  direction of Bibek Nagpal, who chose the scope and the goals. This covers:
  - statements and proofs;
  - the infrastructure files (`GlobalODE.lean`, `Digamma.lean`, `HermiteAll.lean`,
    `KummerBasis.lean`, …);
  - the upstream candidate in `Upstream/`;
  - the documentation files (`FORMALIZATION.md`, `CONTRIBUTIONS.md`, `UPSTREAM.md`,
    `PROGRESS.md`, this file).
- **Novelty and literature checks.** The AI agent searched GitHub and the web for Mathlib PRs and
  related formalizations. The findings are recorded with dates in `UPSTREAM.md` and
  `CONTRIBUTIONS.md`.

## How correctness is established

Correctness rests on the Lean kernel, not on trust in the AI.
- Every theorem is checked by Lean `v4.36.0` against Mathlib `v4.36.0`.
- No `sorry`, `admit`, `axiom` or `native_decide` is used.
- `scripts/Audit.lean` prints the axioms of every headline theorem. Only `propext`,
  `Classical.choice` and `Quot.sound` appear.

What the kernel does **not** check is whether a Lean statement faithfully expresses the paper's
informal claim. The faithfulness of each statement is argued in `FORMALIZATION.md` (section
"Faithfulness"). There, every hypothesis that was made explicit, weakened or strengthened is
listed.

## Human review status

The formal statements have been **self-assessed by the AI agent** against the paper. They have
not yet been independently peer-reviewed. Before any public registration (e.g. Palomar) or
submission (Lean Pool, Mathlib), the responsible maintainer should review:
1. the headline statements in `Challenge.lean`;
2. the faithfulness table in `FORMALIZATION.md`.

For registries that ask for it, the appropriate values are:
- `automation.methods: agent` (Palomar);
- `provenance: AI` (Lean Pool);
- `review.status: agent-reviewed` (Palomar), until a human review has taken place.
