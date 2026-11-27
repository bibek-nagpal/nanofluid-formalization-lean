# What the formalization adds to the paper

This file lists every place where the Lean development:
- weakens an assumption of the paper;
- strengthens or extends a conclusion;
- gives a proof different from the paper's;
- confirms or refines an issue in the literature;
- produces mathematics that may be reusable outside this project.

Each entry names the Lean declaration that certifies it. All declarations listed are audited in
`scripts/Audit.lean` (standard axioms only, no `sorry`).

## 1. Weakened assumptions (same conclusion, fewer hypotheses)

| Paper item | Paper assumes | Lean proves it from | Declaration |
|---|---|---|---|
| Prop. 1 | `F(0) ≥ 0`, `F' ≥ 0`, `F' ≢ 0` (so `F ∈ C¹`) | `F` continuous, nondecreasing and non-constant on `[0,∞)`, `F(0) ≥ 0`; no differentiability of `F` | `prop1_flat`, `prop1_curved` |
| Lemma 1 | `c, h₀ ∈ C¹` | `c, h₀` continuous, `h₀/c` differentiable; `y` merely differentiable | `asym_comparison` |
| Lemma 2 | `m` continuous | no continuity of `m` | `growth_bound` |
| Prop. 2(a), decay of every solution | `F = ξ + δ + r` with `\|r\| + \|r'\| ≤ Ke^{-cξ}` | only `F/ξ → 1`, `F' → 1` | `prop2a_tendsto` |
| Prop. 2(b) | `F ∈ C²[0,∞)`, `F∞ > 0` | `F∞ > 0` not needed | `prop2b_envelope`, `prop2b_tendsto` |
| Prop. 2(c) | `F ∈ C¹` | `F` differentiable | `prop2c` |
| Prop. 6(b) | `F' → 1` and `F'' → 0` | `F' → 1` only; equations only on `(0,∞)` | `prop6b` |
| Prop. 7 | `B ≥ 0` | any `B` | `prop7_flat`, `prop7_curved` |
| Prop. 2(a) slow mode; Prop. 3(1)–(3) | `\|r\| + \|r'\| ≤ Ke^{-cξ}`, `F ∈ C¹[0,∞)` | `F' → 1` and `r = O(ξ⁻¹)` (`Drift`); any real `μ` | `slow_limit`, `exists_slow_mode`, `prop3_selected`, `prop3_truncation` |
| Prop. 2(a) fast mode | `\|r\| + \|r'\| ≤ Ke^{-cξ}` | `Drift` gives `H_f ∼ Cx^{μ-1}e^{-ε∫F}`; `r ∈ L¹` gives the Gaussian form | `fast_asymptotics`, `fast_asymptotics_gauss` |
| Prop. 5(2), positivity of `H_sel` | `S = 0` | any `S ≥ 0` | `prop5_positive` |
| Prop. 4, eigenvalues and comparison | `\|r\| + \|r'\| ≤ Ke^{-cξ}`, `F ∈ C¹` | `Drift` (`F' → 1`, `r = O(ξ⁻¹)`) | `prop4_eigen`, `prop4_ground` |

None of these changes the meaning of the paper's results; they show that some hypotheses are
there for convenience of exposition rather than necessity.

## 2. Strengthened or newly established conclusions

- **Prop. 2, non-uniqueness, all three cases** (`prop2a_family`, `prop2b_family`,
  `prop2c_family`). The paper's closing sentence of Prop. 2 ("`Nu` takes every real value") needs
  existence of solutions with arbitrary `H'(0)`. The paper takes this for granted. Here it is
  proved from a global existence theorem.
- **Prop. 2(b), uniqueness ingredient.** A nontrivial solution has positive energy at every point.
  This needs uniqueness for the linear initial value problem, which the paper uses implicitly;
  it is proved (`eq_zero_of_zero_at`), and so is `F' → 0` from `F'' ∈ L¹` and `F → F∞`
  (`SheetFlow.deriv_tendsto`).
- **Prop. 5(1), `S = 0`, `0 ≤ μ < 1`.** The closed form is derived from an explicit selected
  solution (`selected_solution`). The paper's proof uses Hermite functions without specifying
  them. Here an integral representation is fixed and Hermite's equation is proved for it
  (`hermite_ode`).
- **Prop. 3(1), (2) for `F = ξ`, `S = 0`, `0 ≤ μ < 1`.** Uniqueness of the selected solution is
  proved with explicit two-sided bounds `H ≍ ξ^{μ-1}e^{-εξ²/2}` (`selected_problem`), and so is
  convergence of truncations. Here the error term is explicit: `Nu_L − Nu_sel = D/I(L)` with
  `I(L) ≥ L` (`truncation_converges`).
- **Prop. 3(2),(3), general drift.** For large `L`, the truncated problem has a *unique*
  solution, and the convergence is in `C¹` on every `[0, T]` (`prop3_truncation`). In the
  resonant case, "they do not converge" is sharpened to `|H_L'(0)| → ∞` (`prop3_resonance`).
- **Prop. 5(1) for every `S`, `0 ≤ μ < 2`.** The paper's Hermite formula for `Nu_*` is proved with
  an explicit definition of `H_ν` for `ν < 1` (`hermiteH`). For `μ < 1` the non-resonance condition
  `H_ν(x_S) ≠ 0` always holds (`prop5_selected`, `prop5_selected_ge_one`).
- **Prop. 5(2) on `(1, 2)`.** `Nu_* < 0` is proved for the Nusselt number of the actual selected
  solution, not only for the closed-form expression (`prop5_S0_ge_one` with `NuStar_neg`). The first
  resonance `μ_c = 2` is proved on the ODE side: the fast mode `ξe^{-εξ²/2}` vanishes at the wall
  (`prop5_resonance_two`).
- **Prop. 5(1) for every `μ ≥ 0` and every `S`** (`prop5_selected_all`). The Hermite function `H_ν`
  of every real order is defined explicitly (`hermite`), with `H_ν' = 2νH_{ν-1}` and
  `H_ν(0) = 2^ν√π/Γ((1-ν)/2)` proved. At `S = 0` the resonance set is exactly `{2, 4, 6, …}`, and
  `Nu_*` equals the closed form off it (`prop5_S0_all`).
- **New observation: `Nu_* = 0` at every odd `μ` for `S = 0`.** The paper mentions only `μ = 1`.
  The reason is that the even Kummer solution `E` is itself the fast mode at odd `μ`
  (`kummer_slow`).
- **Prop. 4, stationary part, without spectral theory.** Four statements are proved by ODE
  arguments alone:
  - eigenvalues in `L²_ρ` are exactly the `q` with `H_f(0) = 0`, and they are simple
    (`prop4_eigen`);
  - given a positive eigenfunction, `q₁` is the lowest eigenvalue;
  - `H_sel > 0` for `q < q₁`, and every selected solution changes sign for `q > q₁`;
  - `⟨H_sel, φ₁⟩_ρ = φ₁'(0)/(q₁ - q)` (`prop4_ground`).

  For `F = ξ` the spectrum is exactly `{2kε}`, and the sign change holds for every `μ > 2`
  (`prop4_S0`). This completes Prop. 5(2) on the ODE side.
- **Prop. 4(1), time-dependent part.** Two results are proved without semigroup theory:
  - the spectral gap `εμ₁ ∫ρG² ≤ ∫ρG'²`, from Picone's inequality with the ground state;
  - energy decay `‖G(t)‖²_ρ ≤ e^{-2(q₁-q)t}‖G(0)‖²_ρ` for every classical solution on `[0, L]`,
    uniformly in `L` (`spectral_gap`, `energy_decay`, `prop4_startup`).

  For `F = ξ` this holds with the explicit `q₁ = 2ε` (`prop5_startup_S0`). The start-up
  initial condition is imposed in `L²_ρ`, as in the paper. An earlier version imposed it
  pointwise together with continuity at `t = 0`. That made the hypotheses contradictory at the
  corner `(0, 0)` and the theorems vacuous; see the correction note in `FORMALIZATION.md`.
- **Ground state for a general drift, without spectral theory.** The paper takes `q₁` from discreteness
  of the spectrum of `T`. Here a positive ground state with `q₁ > 0` is constructed by shooting, using:
  - Sturm–Picone oscillation for large `μ`;
  - nonoscillation for `μ ≤ 0`;
  - Grönwall continuous dependence on `μ`;
  - slow-mode tail bounds uniform in `μ` (`exists_groundState`).

  Hence Prop. 4 holds unconditionally for every drift satisfying `Drift` (`prop4_general`).
- **Prop. 4(3), growth, with an exact law.** On truncated domains, the projection on the Dirichlet
  ground state evolves exactly as `e^{ε(μ-μ_L)t}`, and `μ_L → μ₁`. The paper's "grows like
  `e^{(q-q₁)t}`" is thus proved for classical solutions (`prop4_growth`, `tendsto_muL`). The
  hypothesis `q ≠ q_L` turns out to be automatic.
- **Prop. 4 on the half-line for `F = ξ`: existence, sharp rate and exact asymptotics, without
  semigroup theory.** The change of variables `x = ξe^{εt}`, `τ = (e^{2εt} - 1)/(2ε)` turns the
  start-up equation into the heat equation. The method of images then gives an explicit
  classical solution of (4.4) on `[0, ∞)` (`startup_exists`). The elementary bound
  `0 ≤ D(τ,x,y) ≤ (4πτ)^{-1/2}xy/τ` on the Dirichlet kernel gives the rate `e^{-(q₁-q)t}` directly
  (`startup_rate`). Dominated convergence gives the exact profile
  `e^{(q₁-q)t}(H - H_sel) → κ ξe^{-εξ²/2}` with `κ ≠ 0` (`startup_asymp`). A gradient bound gives `C¹`
  convergence (`startup_rate_deriv`). Gaussian decay obtained by completing the square gives
  two-sided bounds `c e^{-2(q₁-q)t} ≤ ‖H(t) - H_sel‖²_ρ ≤ C e^{-2(q₁-q)t}` in `L²_ρ(0, ∞)`
  (`startup_L2`, `startup_L2_lower`). This is stronger than the paper's statement: the limit
  profile is identified as the ground state, so the rate is sharp for `q < q₁`, and growth for
  `q > q₁` holds pointwise and in `L²_ρ`.
- **Uniqueness of the start-up solution for every drift.** The paper uses semigroup theory in
  `L²_ρ`. Here a cut-off energy with `φ_L = 1 - (ξ/2L)²` and Young's inequality proves uniqueness among
  classical solutions bounded in `L²_ρ`. No decay of derivatives at infinity and no joint continuity are
  assumed (`halfline_unique`, `startup_class_unique`). With existence, (4.4) is well posed for
  `F = ξ` (`prop4_S0_wellposed`).
- **Prop. 4, the spectrum, by oscillation theory instead of a compact embedding.** For every
  admissible drift the Dirichlet eigenvalues form an infinite sequence `q₁ < q₂ < ⋯ → ∞` of simple
  eigenvalues without finite accumulation points (`prop4_spectrum`). The proof combines:
  - a uniform bound on zero counts, using the comparison function `e^{-ξ}` in the far field;
  - strict growth of the zero count along eigenvalues;
  - local constancy of the zero count of the shooting solution away from eigenvalues, which makes
    each `μ_k = inf {μ : Z(μ) ≥ k}` an eigenvalue.
- **Rigorous numerics.** The numerical values in Prop. 5 are certified: `Nu_* = 1.434` at `μ = 2.5`
  (an enclosure of `Γ(1/4)` from Bohr–Mollerup convexity) and `μ* = 0.3967, 0.3198, 0.2546`
  (telescoping tail bounds for the digamma half-shift).

- **Prop. 2(a), Kummer basis.** Kummer's function is constructed as a power series. Its ODE is
  proved, `E` and `O` are shown to form a basis, and the paper's claim about which slow components
  vanish is proved (`kummer_basis`, `kummer_slow`).
- **Prop. 5(3).** Existence and uniqueness of the reversal threshold `μ*` is proved for every
  `A₆/D > 0`, not only for the three quoted values (`exists_unique_threshold`,
  `reversal_threshold`).
- **Obs. 4** is made quantitative. The printed and derived equations differ by exactly
  `2A₁κFF'/R³ + A₄Gr(H'' + H'/R − H' − H/R)`, so a solution of the parent equations can satisfy
  the printed one only where `A₁κFF' = 0` (`printed_sub_derived`, `printed_inconsistent`).

## 3. Proofs that differ from the paper's

| Result | Paper's proof | Lean proof |
|---|---|---|
| Lemma 1 | l'Hôpital's rule | comparison functions `ηN ± W` that are eventually monotone; no l'Hôpital |
| Prop. 2(a), decay | Kummer-function asymptotics of both modes plus a contraction argument | energy decay, then `Z = H' + (q/(εF))H = O(ξ⁻³)` (`decay_forced`), then a differential inequality for `H²` (`tendsto_zero_of_diff_ineq`); no special functions |
| Prop. 5(3), monotonicity of `g` | series for `ψ(1−μ/2) − ψ((1−μ)/2)` | only log-convexity of `Γ` and `ψ(x+1) = ψ(x) + 1/x`, which give the half-shift series by telescoping with a vanishing tail |
| Prop. 5(1) | Hermite functions `H_ν`, `H_ν' = 2νH_{ν−1}` | integral representation, differentiation under the integral sign and one integration by parts |
| Prop. 3(1) (`F = ξ`) | mode decomposition `α_L H_s + β_L H_f` | Wronskian `W = W(0)e^{-εξ²/2}` and two-sided integral bounds; no slow mode is constructed |
| Prop. 3(2) (`F = ξ`) | asymptotics of both modes | reduction of order: the truncated solution is `H(1 − I(ξ)/I(L))` in closed form |
| Prop. 2(a), slow mode (general drift) | Kummer asymptotics / contraction | energy `w² + ξ²w'²` for `w = x^μH`, then `decay_forced` and a monotone sandwich (`two_scale`); no fixed-point argument |
| Prop. 3, general drift | `H_L = α_L H_s + β_L H_f` with both asymptotics | only the limit functional `Λ(H) = lim x^μH` is used: `ker Λ` is the fast line, and `Λ(H_L)` fixes `H_L` |
| Prop. 2(a), fast mode | asymptotics of Kummer `U` | reduction of order `H_s∫_ξ^∞ e^{-εΦ}/H_s²` and a Laplace tail estimate by comparison functions (`laplace_tail`) |
| Prop. 5(1), `1 ≤ μ < 2` | `H_ν' = 2νH_{ν-1}` | the fast solution for `μ` is the derivative of the fast solution for `μ − 1` |
| Prop. 5(1), every `μ` | Hermite functions, `H_ν' = 2νH_{ν-1}`, `H_ν(0)` from tables | `H_ν` for `ν ≥ 1` by the three-term recurrence, starting from the integral representation; `H_ν(0)` from Legendre's duplication formula and the recurrence; the Nusselt formula by induction on `⌊μ⌋` |
| Prop. 4, eigenvalues | self-adjointness, compact resolvent, unitary map to `L²` | directly in `L²_ρ`: `ρH_f² ≤ Ce^{-ξ}`, while `ρH² ≥ c > 0` for a nonzero slow amplitude (`Φ ≥ ξ²/2 + O(ξ)`) |
| Prop. 4(2),(3) | the same identity, integrated over `(ξ*, ∞)` | the identity as a derivative, with strict monotonicity of `W = ρ(φ₁'H - φ₁H')` and `W → 0`; no integrals except for `⟨H_sel, φ₁⟩_ρ` |
| Prop. 2(a), Kummer basis | Kummer-function asymptotics | the slow-component claim follows from the explicit fast solution and `H_ν(0)` |

## 4. Issues in the literature

- **No errors were found in the paper's formalized results.** Every proof in scope was re-derived.
  Numerical checks of quoted values were also redone; for example `Nu* = 1.434` at `μ = 2.5`,
  `ε = D = 1` was recomputed as `√2·Γ(−1/4)/Γ(−3/4) = 1.43398`.
- **Sandeep et al. (2026), printed closure (paper's Obs. 1)** — confirmed formally: the printed
  closure tends to `α = 1 + h/(2a) ≠ 1` as `φ → 0` (`printed_closure_limit`), so it cannot
  describe a vanishing particle concentration.
- **Sandeep et al. (2026), printed pressure-free equation (paper's Obs. 4)** — confirmed formally
  and made quantitative (see §2).
- **Sandeep et al. (2026), source and far-field conditions** — the paper's Props. 6 and 7, which
  show that the published formulation admits no solution with the stated far-field behaviour, are
  formalized under weaker hypotheses (see §1).

## 5. Reusable mathematics and its upstream status

| Development | Content | Related Mathlib work (checked 2026-11-26) | Assessment |
|---|---|---|---|
| `Upstream/Mathlib/Analysis/ODE/GlobalExistence.lean` (from `GlobalODE.lean`) | global existence on `[a,b]` and `[a,∞)` for time-dependent fields that are Lipschitz uniformly on compact time intervals; linear systems `x' = A(t)x + b(t)` | Mathlib has only local Picard–Lindelöf. Open PR #44680 treats autonomous globally Lipschitz fields (a global flow); open PR #26413 constructs maximal solutions. Neither covers time-dependent fields. | **Upstream candidate.** Written in Mathlib style (module system, `IsIntegralCurveOn`); see `UPSTREAM.md`. |
| `Digamma.lean` | real `ψ = Γ'/Γ`: recurrence, monotonicity, continuity, half-shift series and its monotonicity | Open PR #43556 adds `Real.digamma` with the recurrences, `Real.monotoneOn_digamma`, `abs_digamma_sub_log_le` and the full Gauss series. | **Not proposed separately**: largely duplicated by #43556. After that merges, rebase `Digamma.lean` on `Real.digamma`; the half-shift results could then be contributed as short corollaries of Gauss' series. |
| `GlobalODE.linear_second_order_unique` | uniqueness for `H'' + pH' + qH = 0` with continuous coefficients | Mathlib has Grönwall-based uniqueness for first-order systems only. | Short corollary; could be added to the upstream file. |
| `SlowMode.two_scale`, `FastMode.laplace_tail` | convergence with explicit error for `w'' + aw' + bw = 0` with `a ≳ x`, `x²b` bounded; `∫_x^∞ g ∼ g/c` for `g' = -cg` | No counterpart found. | Possible later contributions after restating with `IsEquivalent`. |
| `AsymptoticComparison.lean`, `ModeBounds.lean`, `FlatDecay.lean` | asymptotic comparison (Lemma 1), growth bound for `w'' = mw` (Lemma 2), forced linear decay, decay from a differential inequality | No direct Mathlib counterpart found. | Possible later contributions; they need generalisation (e.g. to `IsBigO` forms) before review. |
| `HermiteSelected.lean`, `HermiteAll.lean` | Hermite functions of every real order (integral representation and recurrence), `H_ν' = 2νH_{ν-1}`, `H_ν(0) = 2^ν√π/Γ((1-ν)/2)` | Mathlib has Hermite *polynomials* only; no PR on Hermite functions of non-integer order or parabolic cylinder functions found (search 2026-11-26). | **Candidate.** Before review it needs: the standard normalization `D_ν`; the ODE `y'' - 2zy' + 2νy = 0` for every order; and agreement with `Polynomial.hermite` at integer `ν`. |
| `KummerBasis.lean` | Kummer's `M(a,b,z)` (`b > 0`) as a real power series; termwise derivative; Kummer's equation | The pinned Mathlib has the generalized *regularized* hypergeometric function `Complex.regularizedHGFun` (PR #41980), with convergence and analyticity but no differential equation. | **Candidate:** Kummer's equation for `regularizedHGFun {a} {b}`. This needs a bridge `M(a,b,z) = Γ(b) · regularizedHGFun {a} {b} z`, not yet proved. The termwise-derivative lemma `hasDerivAt_psum` duplicates what `HasFPowerSeriesOnBall` gives and is not proposed. |
| `StartupSpectral.lean`, `Upstream/…/Sturm.lean`, `Kneser.lean` | Sturm comparison with a positive ground state; general Sturm comparison and separation theorems, zero isolation, oscillation criteria, Kneser's theorem, Sturm–Picone theorem | No Sturm–Liouville or ODE oscillation theory in Mathlib or in open PRs ("Sturm" hits are polynomial Sturm sequences). | **Upstream candidate, written**: `Upstream/Mathlib/Analysis/ODE/Sturm.lean`, `SturmPicone.lean`, `Kneser.lean` (see `UPSTREAM.md` §5). |
