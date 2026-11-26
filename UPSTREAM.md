# Upstream (Mathlib) contribution candidates

## 1. Global existence for time-dependent Lipschitz ODEs (ready for review)

**File:** `Upstream/Mathlib/Analysis/ODE/GlobalExistence.lean`. It builds as the Lake library
`Upstream` against the pinned Mathlib, using the module system (`module`, `public import`,
`@[expose] public section`), exactly as a Mathlib file would. It does not depend on this project.

**Statements** (namespace `ODE`, in terms of Mathlib's `IsIntegralCurveOn`):
- `exists_isIntegralCurveOn_Icc_of_lipschitzWith`: `v t` is `K`-Lipschitz for all `t ∈ [a, b]` and
  `t ↦ v t x` is continuous on `[a, b]` ⟹ for every `x₀` there is `γ` with `γ a = x₀` and
  `IsIntegralCurveOn γ v (Icc a b)`.
- `exists_isIntegralCurveOn_Ici_of_lipschitzWith`: the same on `[a, ∞)`, assuming a Lipschitz
  constant on every `[a, T]`.
- `exists_isIntegralCurveOn_Ici_linear`: for `A : ℝ → E →L[ℝ] E` and `b : ℝ → E` continuous on
  `[a, ∞)`, the system `x' = A t x + b t` has a solution on `[a, ∞)` through every `x₀`.

**Proof idea.** From the Lipschitz bound, `‖v t x‖ ≤ K‖x‖ + B`. Hence `IsPicardLindelof` holds
on `[s, s + h]` with ball radius `‖x₀‖ + B + 1` and `h = 1/(2K + 1)`, independent of `x₀`. Local
solutions are concatenated on a grid, which a private gluing lemma using
`HasDerivWithinAt.union` handles. On `[a, ∞)` the solutions on `[a, a + n]` agree by
`ODE_solution_unique_of_mem_Icc_right`, and are glued at `⌈t - a⌉₊`.

**Checks already done.**
- Builds with no warnings; `#lint in Upstream` reports no errors (15 linters).
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Lines are at most 100 characters.

**Relation to existing and pending Mathlib work** (GitHub search of `leanprover-community/mathlib4`,
2026-11-26):
- Mathlib master has only the local Picard–Lindelöf theorem (`Mathlib/Analysis/ODE/ExistUnique.lean`)
  and global *uniqueness* (`ODE_solution_unique_univ`, PR #23308).
- PR #44680 (open), `Mathlib/Analysis/ODE/LipschitzFlow.lean`: the global flow of an *autonomous*
  globally Lipschitz field `v : E → E`. It does not cover time-dependent fields, so linear systems
  with variable coefficients are out of its scope.
- PR #26413 (open): existence of maximal solutions under Picard–Lindelöf conditions. Global
  existence would still need a non-blow-up argument; the theorem here supplies it directly for the
  uniformly Lipschitz case.
- PR #42148 (open): Peano existence. It gives no uniqueness and only local solutions.

**Before opening a PR.**
1. Replace `[Author]` in the header with the contributor's name(s).
2. Move the file to `Mathlib/Analysis/ODE/GlobalExistence.lean` and add it to `Mathlib.lean`.
3. Coordinate with the author of #44680 (Zulip `#mathlib4 > ODE`): the autonomous result there
   could be stated as a special case, or this file could be placed next to it.
4. Possible review requests: an `Iic`/`univ` version (time reversal via
   `IsIntegralCurveOn.comp_neg`-style lemmas), and a `LocallyLipschitz` formulation.

## 2. Real digamma function: do not submit separately

`NanofluidFormal/Digamma.lean` proves for `ψ = Γ'/Γ` on `(0, ∞)`: the recurrence; monotonicity;
continuity; a telescoping series for `ψ(b + ½) − ψ(b)`; and that this difference is strictly
decreasing, at least `1/b − 1/(b + ½)`, and tends to `∞` at `0⁺`. Open PR #43556 already adds
`Real.digamma`, its functional equations, `Real.monotoneOn_digamma`, `|ψ x − log x| ≤ 1/x` and the
full Gauss series `Real.digamma_eq_gaussSeries`.

Recommendation: wait for #43556. Then refactor `Digamma.lean` onto `Real.digamma`. The facts
specific to `ψ(b + ½) − ψ(b)` could then be offered as short corollaries of Gauss' series, together
with strict concavity of `ψ`, which #43556 does not include.

## 3. Later candidates (need generalisation first)
- Hermite functions of non-integer order via `∫₀^∞ t^{-ν-1} e^{-t²-2tz} dt`
  (`HermiteSelected.lean`): Mathlib has only Hermite polynomials. Needs extension to all orders
  (recurrence `H_{ν+1} = 2zH_ν − H_ν'`) and the standard normalization.
- Asymptotic comparison for `y' + cy = h₀(1 + o(1))` (`AsymptoticComparison.lean`), and a growth
  bound for `w'' = mw` with `m → m∞` (`ModeBounds.lean`): would need restating in `IsEquivalent` /
  `IsBigO` language with filters other than `atTop`.
