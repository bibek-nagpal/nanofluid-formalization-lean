# Upstream (Mathlib) contribution candidates

> **Status (2026-11-28): not pursued.** Mathlib's contribution guidelines ("Use of AI") require
> the PR author to disclose AI use, to label substantially LLM-generated PRs `LLM-generated`, to
> write PR descriptions and Zulip comments in their own words (LLM-written comments are not
> allowed), and to understand and justify every design decision without AI. The maintainer has
> decided not to do this manual work, so no Mathlib PR is planned. The files in `Upstream/` remain
> part of this project, and the analysis below is kept in case that decision changes. Mathlib master
> was at `v4.37.0-rc1` on 2026-11-28; any PR would first need porting from `v4.36.0`.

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
1. Done: the header names the contributor (Bibek Nagpal) and the Apache 2.0 licence used by Mathlib. Check Mathlib's current contribution guidelines (including any policy on AI-generated code) and disclose the AI assistance in the PR description (see `AI_DISCLOSURE.md`).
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

## 4. Candidates added with Prop. 4/5 work (2026-11-26)

The search covered Mathlib PRs for "hypergeometric", "Kummer", "Hermite", "Sturm" and "ODE
global", first page of results only.
- **Kummer's equation** for `₁F₁`.
  - The pinned Mathlib already has `Complex.regularizedHGFun a b`
    (`Mathlib/Analysis/SpecialFunctions/RegularizedHypergeometric.lean`, PR #41980, merged). It
    covers convergence and analyticity, but not the differential equation.
  - `KummerBasis.kummer_ode` proves the equation for a real power-series version.
  - A Mathlib contribution would state the ODE for `regularizedHGFun {a} {b}` directly. This needs
    termwise differentiation through `FormalMultilinearSeries`, and the bridge
    `M(a,b,z) = Γ(b) · regularizedHGFun {a} {b} z`.
  - No PR on this was found.
- **Hermite functions of every real order** (`HermiteAll.lean`).
  - No Mathlib PR on Hermite functions of non-integer order or parabolic cylinder functions was
    found.
  - For Mathlib it would need the ODE `y'' - 2zy' + 2νy = 0` for every order (now derivable from
    `hasDerivAt_hseq` and the recurrence), and agreement with `Polynomial.hermite` at integer
    orders.
- **Sturm comparison** (`StartupSpectral.pos_of_lt`, `neg_of_gt`). Mathlib has no ODE oscillation
  theory; the "Sturm" PRs concern polynomial Sturm sequences. This would need a general statement
  for `(pu')' + qu = 0` before review.
- **`GlobalODE.linear_second_order_unique`.** This short corollary of Grönwall uniqueness could be
  added to the global-existence PR as a follow-up.

## 5. Sturm–Liouville comparison and oscillation theory (ready for review, 2026-11-27)

**Files:** `Upstream/Mathlib/Analysis/ODE/Sturm.lean`, `Upstream/Mathlib/Analysis/ODE/Kneser.lean`.
Both are module-system files with Mathlib-only imports, apart from `Kneser.lean` importing
`Sturm.lean`. They are independent of the nanofluid project.

**Setting.** The equation is `(P u')' + Q u = 0`, with `P > 0` and `P`, `Q` continuous. It is
stated as the system `u' = U/P`, `U' = -Q u` for `u` and its quasi-derivative `U = P u'`, so `P`
need not be differentiable. Derivatives are taken within `[a, b]`, i.e. one-sided at the
endpoints. The predicate is `ODE.IsSturmSolOn P Q s u U`.

**Results.**
- **Wronskian identity:** `(U v - u V)' = (Q₂ - Q₁) u v` (`hasDerivWithinAt_wronskian`). For a
  single equation the Wronskian is constant (`wronskian_eq`).
- **Uniqueness and zeros:**
  - uniqueness from data at any point of `[a, b]`, via Grönwall for `u² + U²`
    (`eq_zero_of_eq_zero`, `eqOn_of_eq`);
  - zeros of nontrivial solutions are simple (`quasiDeriv_ne_zero`) and isolated, with a first
    zero after each zero (`exists_next_zero`).
- **Sturm comparison theorem** (`sturm_comparison`): assume `Q₁ ≤ Q₂`, and that `u` has
  consecutive zeros `a < b`. Then `v` vanishes in `(a, b)`, or else `Q₁ = Q₂` on `[a, b]` and
  `v = k u`. This is the sharp form, with the equality case.
- **Sturm separation theorem** (`sturm_separation`): between consecutive zeros of `u`, a linearly
  independent `v` has exactly one zero.
- **Oscillation criteria for `u'' + Q u = 0`:**
  - `Q ≥ m²` ⇒ a zero in every `[a, a + π/m]` (`exists_zero_of_le_Q`);
  - `Q ≤ m²` ⇒ consecutive zeros are at least `π/m` apart (`le_sub_of_Q_le`).
- **Nonoscillation:** `Q ≤ 0` ⇒ at most one zero (`subsingleton_zeros_of_Q_nonpos`), for general
  `P`.
- **Kneser's theorem:**
  - `t²Q ≤ 1/4` ⇒ at most one zero on `[t₀, ∞)` (`kneser_nonoscillation`);
  - `t²Q ≥ c > 1/4` ⇒ a zero in every `[T, T e^{π/√(c-1/4)}]` (`kneser_oscillation`), hence
    unbounded zeros (`kneser_oscillation_unbounded`);
  - the comparison functions `√t` and `√t sin(ω log(t/T))` are verified explicitly.

**Checks done.**
- The files build with no warnings.
- `#lint in Upstream` reports 0 errors over 37 declarations with 15 linters.
- Every theorem uses only the axioms `propext`, `Classical.choice`, `Quot.sound`.
- Lines are at most 100 characters.

**Relation to Mathlib.** A search of `leanprover-community/mathlib4` PRs for "Sturm" (first page)
found only polynomial Sturm sequences: #43954 (merged), #46274 (merged), #42558 (closed) and
#46276 (open, WIP). No PR on ODE comparison or oscillation theory was found. Mathlib has
Grönwall-based uniqueness for first-order systems, but no Wronskian theory for second-order
equations.

**Before opening a PR.**
1. Re-run the PR search, including Zulip, for "Sturm comparison", "oscillation" and "Wronskian".
2. Discuss the formulation on Zulip `#mathlib4 > ODE` before opening the PR. The open questions
   are:
   - quasi-derivative pairs versus `deriv`;
   - `HasDerivWithinAt` on `Icc` versus `HasDerivAt` on an open set;
   - whether `IsSturmSolOn` should be a structure.
3. The helper lemmas in `Sturm.lean` are general one-variable calculus facts and may already exist
   or belong elsewhere:
   - `monotoneOn_Icc_of_hasDerivWithinAt`, `antitoneOn_Icc_of_hasDerivWithinAt`;
   - `nonneg_of_hasDerivWithinAt_left`;
   - `nonneg_endpoints_of_pos`;
   - `pos_or_neg_of_ne_zero`.
4. Add an entry to `docs/references.bib` for `hartman2002`.
5. Natural follow-ups:
   - done: the Sturm–Picone theorem (`P₁ ≥ P₂`), see below;
   - the Prüfer transformation and zero counting;
   - the Sturm oscillation theorem for Dirichlet eigenfunctions.

**Sturm–Picone theorem** (`Upstream/Mathlib/Analysis/ODE/SturmPicone.lean`, 2026-11-27).
`ODE.sturm_picone`: let `(u, U)` solve `(P₁u')' + Q₁u = 0` and `(v, V)` solve `(P₂v')' + Q₂v = 0` on
`[a, b]`, with `P₁ ≥ P₂ > 0` and `Q₁ ≤ Q₂`. If `a < b` are consecutive zeros of `u`, then `v`
vanishes in `(a, b)` or `v = k u`.
- Only `P₂` and `Q₂` need to be continuous; `P₁` and `Q₁` are arbitrary.
- Picone's identity is proved as a derivative identity (`hasDerivAt_picone`), so no integration
  is needed.
- The endpoint behaviour uses the derivative-quotient limit `f/g → f'/g'`
  (`tendsto_div_of_hasDerivWithinAt`). This is a one-sided l'Hôpital-type fact at a common zero,
  which may already exist in Mathlib in another form; check before upstreaming.
- Lint is clean (41 declarations in `Upstream`), and the axioms are standard.

**Lyapunov's inequality** (`Upstream/Mathlib/Analysis/ODE/Lyapunov.lean`, 2026-11-27).
`ODE.lyapunov_inequality`: a nontrivial solution of `u'' + q u = 0` with `u(a) = u(b) = 0`
forces `4 / (b - a) < ∫ₐᵇ |q|`, with strict inequality.
- The proof uses the mean value theorem at the maximum of `|u|`, then the fundamental theorem of
  calculus for `u'`.
- Strictness: equality would make `u` locally constant where `q ≠ 0`.
- Corollary `ODE.lyapunov_disconjugate`: if `∫ₐᵇ |q| ≤ 4 / (b - a)`, a nontrivial solution has at
  most one zero in `[a, b]`.
- Lint is clean (45 declarations in `Upstream`), and the axioms are standard.

**Picone's inequality** (`Upstream/Mathlib/Analysis/ODE/PiconeInequality.lean`, 2026-11-27).
`ODE.integral_quadratic_nonneg`: let `(Pφ')' + Qφ = 0` have a solution `φ > 0` on `(a, b)`; `φ` may
vanish at the endpoints. Then `∫ₐᵇ (P G'² - Q G²) ≥ 0` for every `C¹` function `G` with
`G(a) = G(b) = 0`.
- This is Jacobi's sufficient condition for a minimum in the calculus of variations, and the source
  of spectral-gap inequalities.
- The proof is by a monotone primitive, with no improper integrals.
- It is used for Prop. 4 (`NanofluidFormal/StartupEvolution.lean`).
- Lint is clean (47 declarations in `Upstream`).
