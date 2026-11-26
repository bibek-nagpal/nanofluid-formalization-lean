# Lean 4 formalization of *Reliability of particle-shape rankings in nanofluid boundary-layer models*

This directory contains a machine-checked formalization (Lean 4 + Mathlib) of the main
theorems of `../paper/main.tex`. All proofs are complete: no `sorry`, `admit` or added axioms.
Every headline theorem depends only on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), as `scripts/Audit.lean` checks.

## Reproducing

```
cd formalization
lake exe cache get          # prebuilt Mathlib (Lean v4.36.0, Mathlib v4.36.0)
lake build                  # builds all of NanofluidFormal
lake env lean scripts/Audit.lean   # prints the axioms of every headline theorem
```
The toolchain is pinned in `lean-toolchain` and the Mathlib commit in `lake-manifest.json`.

## What is formalized

### Proposition 1 and Corollary 1 (sensitivity bound): `SensitivityBound.lean`, `SensitivityPaper.lean`
*Setting.* The source-free energy equation (Br = A = B = 0) at fixed flow:
flat `D H'' + A₅Pr F H' = 0`, curved `D(H'' + H'/R) + A₅Pr (κ/R) F H' = 0`, with `H(0) = 1`,
`H(∞) = 0`, `D = A₆ + Ra`, `Nu = -D H'(0)`.

*Formal results.*
- `prop1_flat_nusselt` and `prop1_curved_nusselt`: **every** classical solution of the BVP has
  `Nu = D/I` (flat) or `Nu = D/(κ I)` (curved), where `I = ∫₀^∞ e^{-u}`,
  `u = ε ∫₀ F` (flat) or `u(s) = εκ ∫₀ˢ F(ξ(s')) ds'` with `s = ln(R/κ)` (curved). The curved case
  is reduced to the flat one through the substitution `ξ = κ(eˢ - 1)`.
- `prop1_flat` and `prop1_curved`: `Nu` is differentiable in `A₆` and
  `∂ ln Nu/∂ ln A₆ = (A₆/D)(1 - ⟨u⟩)`, with `0 < ∂ ln Nu/∂ ln A₆ < A₆/D`.
- `cor1_flat` and `cor1_curved`: if `A₆ˢ > A₆ᶜ > 0`, then
  `0 < ln(Nuˢ/Nuᶜ) < ln((A₆ˢ + Ra)/(A₆ᶜ + Ra))`.

*Proof structure.* `I` is differentiated under the integral sign (dominated convergence) to get
`I' = -J`. The key inequality `0 < ε J < I`, that is `0 < ⟨u⟩ < 1`, is the paper's argument:
`u ≤ s u_s` by monotonicity of `F`, then integration by parts. It is strict because `F` is not
constant. Corollary 1 follows from strict monotonicity of `ln Nu` and of `ln Nu - ln D`.

### Lemma 1 (asymptotic comparison): `AsymptoticComparison.lean`
`asym_comparison`: if `c > 0` with `∫^∞ c = ∞`, `h₀ ≠ 0`, `(h₀/c)' = o(h₀)` and
`y' + c y ∼ h₀`, then `y ∼ h₀/c`. The proof does not use l'Hôpital. With `E = ∫c`, `N = e^E h₀/c`
and `W = e^E y - N`, the functions `η N ± W` are eventually nondecreasing and `N → ∞`.

### Proposition 6 (curved stagnation flow, uniform free stream): `FarField.lean`, `PressureNonexistence.lean`
- `prop6a`: if `P' = A₁F'²/R` and `F' → 1`, then `P ∼ A₁ ln ξ` and `P → +∞`.
- `prop6b`: with `M = 0` and `Gr ξ H = o(ln ξ)`, the radial and tangential momentum equations
  have **no** solution with `F' → 1`. The proof follows the paper: Lemma 1 gives `F'' ∼ 2 ln ξ/ξ`,
  so `F' ≥ (ln ξ)²/2 - C → ∞`.

### Proposition 7 (free-stream sources): `FarField.lean`
`prop7_flat` and `prop7_curved`: if `F' → 1`, `F/ξ → 1` and
`S∞ = A₃BrM + (A₁A₆/A₂)A ≠ 0`, the energy equation has no solution with `H → 0`. In the flat
case `ξ H' → -S∞/(A₅Pr)`, so `H` diverges logarithmically. In the curved case
`H' → -s/(εκ) ≠ 0`.

### Section 4 (closures, orientation): `Closures.lean`
- Observation 1: the printed layered-sphere closure (`p = 2`) tends to `α = 1 + h/(2a)` as
  `φ → 0`, while the corrected form (`p = 3`) tends to `1`. The ratio printed/corrected is
  `α + cφ + o(φ)` with `c ∝ (α - 1) = h/(2a)`. The closure is homogeneous of degree one.
- Observation 2: the dilute coefficient at `h = 0` is `3g(r-1)/(r+2g)`, which equals Maxwell's
  `3(r-1)/(r+2)` iff `g = 1`; the general dilute coefficient is also proved. The ratio `2.24` is
  checked numerically.
- Observation 3: the cylindrical closure at `h = 0`, `g = 1` is Rayleigh's 2-D formula, with
  dilute coefficient `2g(r-1)/(r+g)`.
- Eq. (4.2): for `r > 1`, `C_φ(t) < C_sph ⇔ t < 1/(r+2)` (with the equality case). Aligned
  cylinders (`t = 0`) always rank below spheres and isotropic ones (`t = 1/3`) always above. The
  threshold `0.085` for `r = 9.79` is checked numerically.
- The coated-sphere closure reduces to bare-core Maxwell when `g = 1` and to `r` when `h = 0`.
  The counterexample values `2.53` and `1.75` (`r = g = 2`, `h/a = 0.5`) are verified.

### Lemma 2 and Proposition 2(c) (decay of every mode): `ModeBounds.lean`
- `growth_bound` (Lemma 2): if `w'' = m w` and `m → m∞`, then for every `η > 0`,
  `|w| + |w'| = O(e^{(√(m∞⁺) + η)ξ})`. Continuity of `m` is not needed.
- `prop2c` (Proposition 2(c), curved stagnation flow): if `F/ξ → 1`, `F' → 1` and `q > 0`, then
  every solution of `H'' + ((1 + εκF)/R)H' + qH = 0` satisfies
  `|H| + |H'| = O(e^{-(σ-η)ξ})` with `σ = εκ/2 - Re√(ε²κ²/4 - q) > 0`. In particular every
  solution tends to `0`, so `H(∞) = 0` imposes no condition. The proof uses the paper's Liouville
  transform `H = e^{-Ψ}w` and Lemma 2.

### Proposition 2(b) (curved stretching sheet): `PropTwoB.lean`
The hypotheses are those of the paper: `F` is `C²` on `[0,∞)`, with `F(0) ≥ 0`, `F' ≥ 0`,
`F → F∞` and `F'' ∈ L¹`. The ODE is `H'' + ((1 + εκF)/R)H' + qH = 0` with `ε, κ, q > 0`, and
`Ψ(ξ) = ½∫₀^ξ (1 + εκF)/R`.
- `prop2b_envelope`: for every solution there are `ξ₀`, `c₂ > 0` with
  `(H² + H'²/q)^{1/2} ≤ c₂e^{-Ψ}` on `[ξ₀,∞)`. If the solution is nontrivial there is also
  `c₁ > 0` with `c₁e^{-Ψ} ≤ (H² + H'²/q)^{1/2}` there.
- `prop2b_psi_bound`: `e^{-Ψ} ≤ (κ/R)^{a₀/2}` with `a₀ = 1 + εκF(0)`.
- `prop2b_algebraic`: if `F∞ - F = O(R^{-γ})` with `γ > 0`, then `e^{-Ψ} ≍ R^{-a∞/2}`
  (`IsTheta`), with `a∞ = 1 + εκF∞`.
- `prop2b_tendsto`: every solution tends to `0`.

The proof is the paper's. `H = e^{-Ψ}w` gives `w'' + Qw = 0`, and the energy `𝓕 = w'² + Qw²`
satisfies `𝓕' = Q'w²`. Then `|𝓕'| ≤ (2/q)|Q'|𝓕` once `Q ≥ q/2`, and `|Q'|` is bounded by the
integrable function `(1 + 2/κ)(εF' + A/R²) + ε|F''|`, so `𝓕` stays between two positive
constants. Two facts the paper uses implicitly are also proved here: `F' → 0` (it follows from
`F'' ∈ L¹` and boundedness of `F`), and uniqueness for the linear ODE (needed so that a
nontrivial solution has positive energy at `ξ₀`). The envelope proof needs a raised heartbeat
limit (`set_option maxHeartbeats 1600000 in`). That is an elaboration-time resource setting,
not an axiom.

### Proposition 2(a) (flat stagnation flow): `FlatDecay.lean`
- `prop2a_tendsto`: if `F/ξ → 1`, `F' → 1` and `ε, q > 0`, every solution of
  `H'' + εFH' + qH = 0` tends to `0`. The paper derives this from Kummer-function asymptotics of
  the two modes. The formal proof is direct and needs no special functions:
  1. the energy `H'² + qH²` is nonincreasing, so `H` is bounded;
  2. `Z = H' + (q/(εF))H` satisfies `Z' = -aZ - bH` with `a ~ εξ` and `b = O(ξ⁻²)`, so
     `Z = O(ξ⁻³)` (`decay_forced`);
  3. `(H²)' ≤ -(μ₀/ξ)H² + O(ξ⁻³)` forces `H² → 0` (`tendsto_zero_of_diff_ineq`).
- `decay_forced` and `tendsto_zero_of_diff_ineq` are general comparison lemmas.

### Proposition 2, non-uniqueness conclusion: `PropTwoFamily.lean`, `FlatDecay.lean`
The paper states that "`H(∞) = 0` imposes nothing: the solutions with `H(0) = 1` form a
one-parameter family on which `Nu` takes every real value". This is now proved in all three
cases: `prop2a_family` (flat stagnation), `prop2b_family` (curved sheet) and `prop2c_family`
(curved stagnation). For every `N ∈ ℝ` there is a solution with `H(0) = 1`, `H → 0` and
`-D H'(0) = N`. Existence comes from the global existence theorem below; decay comes from
Props. 2(a)–(c).

### Global existence for ODEs (general infrastructure): `GlobalODE.lean`
Mathlib's Picard–Lindelöf theorem is local. Here the local solutions are chained, using an
existence time `1/(2K+1)` that does not depend on the initial point:
- `exists_hasDerivWithinAt_Icc`: if `f t` is `K`-Lipschitz for all `t ∈ [a, b]` and continuous
  in `t`, a solution exists on all of `[a, b]`;
- `exists_hasDerivWithinAt_Ici`: if there is a Lipschitz bound on every `[a, T]`, a solution
  exists on `[a, ∞)` (glued using uniqueness);
- `exists_linear_second_order`, `linear_second_order_unique`: `H'' + pH' + qH = 0` with `p, q`
  continuous on `[a, ∞)` has a unique solution for any `H(a)`, `H'(a)`.
- A version in Mathlib style (module system, `IsIntegralCurveOn`) is in
  `Upstream/Mathlib/Analysis/ODE/GlobalExistence.lean`; see `UPSTREAM.md`.

### Observation 4 (pressure elimination): `PressureElimination.lean`
- `pressure_elimination`: the radial equation `P' = A₁F'²/R` and the tangential equation
  `2κP/R = G` imply the fourth-order equation (6.1), as an identity of derivatives
  (`F ∈ C⁴`, `H ∈ C¹`).
- `printed_inconsistent`: the pressure-free equation printed in Sandeep et al. (2026), Eq. (14),
  differs from (6.1) by `2A₁κFF'/R³ + A₄Gr(H'' + H'/R - H' - H/R)`. So a solution of the parent
  equations (with `A₄Gr = 0`) can satisfy the printed equation only where `A₁κFF' = 0`.

### Real digamma function (general infrastructure): `Digamma.lean`
Mathlib has only the complex digamma function. For `ψ = Γ'/Γ` on `(0, ∞)` this file proves:
the recurrence `ψ(x+1) = ψ(x) + 1/x`; that `ψ` is monotone (from log-convexity of `Γ`); that
`ψ` is continuous (from holomorphy of `Γ`); and the series
`ψ(b+½) - ψ(b) = lim Σ_{k<n} (1/(b+k) - 1/(b+k+½))`. The series gives that `b ↦ ψ(b+½) - ψ(b)`
is strictly decreasing, at least `1/b - 1/(b+½)`, and tends to `∞` as `b → 0⁺`. None of this
differentiates `Γ` term by term.

### Proposition 5 for `S = 0`: `HermiteSelected.lean`, `ExactSelected.lean`, `ExactThreshold.lean`
- **Closed form derived** (`selected_solution`, positive-flux branch `0 ≤ μ < 1`). The integral
  representation `K(z) = ∫₀^∞ t^{-μ}e^{-t²-2tz}dt` of the Hermite function `H_{μ-1}` satisfies
  Hermite's equation (`hermite_ode`, by differentiation under the integral sign and integration
  by parts). `H = e^{-εξ²/2}K(√(ε/2)ξ)/K(0)` then solves the flat equation `H'' + εξH' + μεH = 0`,
  with `H(0) = 1`, `H > 0`, `H ≤ e^{-εξ²/2}` and zero slow-mode amplitude `H = o(ξ^{-μ})`. Its
  Nusselt number is exactly `√(2A₅PrD) Γ(1-μ/2)/Γ((1-μ)/2)`, the closed form used below.
- **Prop. 5(2) and Cor. 2 at `S = 0`** (`ExactSelected.lean`):
  - `Nu* > 0` on `[0, 1)`, `Nu* → 0` at `μ = 1`, and `Nu* < 0` on `(1, 2)`;
  - at fixed `C`, `∂Nu*/∂A₆ = Nu*/(2D)` has the sign of `1 - μ`, so there is no reversal on the
    positive-flux branch;
  - `Q_μ(0) > 0`.
- **Prop. 5(3)** (`ExactThreshold.lean`):
  - at fixed `B`, `∂ ln Nu*/∂ ln A₆ = A₆/(2D) - g(μ)/2` with `g(μ) = μ[ψ(1-μ/2) - ψ((1-μ)/2)]`;
  - `g` is continuous and strictly increasing on `[0, 1)`, with `g(0) = 0` and `g → ∞` as
    `μ → 1⁻`;
  - so `g(μ*) = A₆/D` has a unique root `μ* ∈ (0, 1)`, and a higher conductivity lowers `Nu*`
    iff `μ > μ*`.

The results in `ExactSelected.lean` are stated for the closed form. On `0 ≤ μ < 2` that formula
is now *derived* as the Nusselt number of the unique selected solution (`selected_solution`,
`selected_problem`, `prop5_S0_ge_one`).

### Proposition 3 for `F = ξ`, `S = 0`, `0 ≤ μ < 1`: `SelectedUniqueness.lean`, `Truncation.lean`
- `selected_problem` (Prop. 3(1)): the selected problem `H(0) = 1`, `H = o(ξ^{-μ})` has exactly
  one solution on `[0, ∞)`, the Hermite-integral solution, and its Nusselt number is the closed
  form. Proof: the two-sided bounds `c z^{μ-1} ≤ K(z) ≤ Γ(1-μ)(2z)^{μ-1}` give
  `H ≍ ξ^{μ-1}e^{-εξ²/2}`. The Wronskian `W = HG' - H'G` of a second solution with `G(0) = 0` is
  `W(0)e^{-εξ²/2}`, so `(G/H)' ≳ W(0)ξ^{2-2μ}e^{εξ²/2}` and `|G| ≳ ξ^{-μ}` unless `W(0) = 0`.
- `truncation_converges` (Prop. 3(2)): for every `L > 0`, `H_L = H(1 - I(ξ)/I(L))` with
  `I = ∫₀^ξ e^{-εt²/2}/H²` solves the truncated problem `H_L(0) = 1`, `H_L(L) = 0`. Moreover
  `-D H_L'(0) = Nu_sel + D/I(L) → Nu_sel`, and `H_L → H`, `H_L' → H'` uniformly on every `[0, X]`
  (`I(L) ≥ L`).
- Uniqueness of `H_L`, Prop. 3(3) and the general drift are proved in the next section.

### Propositions 2(a) and 3 for a general drift `F = ξ + δ + r`: `SlowMode.lean`, `SelectedGeneral.lean`, `FastMode.lean`
Hypotheses (`Drift`): `F` continuous on `[0, ∞)` and differentiable on `(0, ∞)`, `F' → 1`, and
`r = F - ξ - δ = O(ξ⁻¹)`. The paper's `|r| + |r'| ≤ Ke^{-cξ}` implies these (`Drift.of_exp`).
Write `x = ξ + δ` and `μ = q/ε`. A solution is a pair `(H, H')` on `[0, ∞)`, with one-sided
derivatives at `0` (`IsSol`).
- **Slow limit** (`slow_limit`): for every solution, `ℓ = lim x^μ H` exists and
  `x^{μ+1}H' → -μℓ`, for every real `μ`. Proof: `w = x^μ H` satisfies `w'' + aw' + bw = 0` with
  `a ∼ εξ` and `ξ²b` bounded. The energy `w² + ξ²w'²` grows by at most a factor `e^{(1+B)/X}`
  (`energy_bound`), so `w` is bounded. Then `w' = O(ξ⁻²)` (`decay_forced`), and a monotone
  sandwich gives the limit with an explicit error bound (`two_scale`). The error bound shows that
  `ℓ ≠ 0` for data `w(X) ≠ 0`, `w'(X) = 0` at a fixed large `X` (`slow_limit_ne_zero`).
- **Slow mode** (`exists_slow_mode`): a solution with `H_s = x^{-μ}(1 + o(1))` and
  `H_s' = -μx^{-μ-1}(1 + o(1))`.
- **Fast mode** (`fast_mode`): there is a nontrivial solution with `H = o(x^{-μ})`, and the
  solutions with this property form a line. Asymptotics (`fast_asymptotics`):
  `H_f = C x^{μ-1} e^{-ε∫₀^ξ F}(1 + o(1))` and `H_f' = -εxH_f(1 + o(1))`. If `r` is integrable
  (`fast_asymptotics_gauss`, implied by the paper's hypothesis, `integrableOn_rem_of_exp`), then
  `H_f = C' x^{μ-1}e^{-εx²/2}(1 + o(1))`, which is the paper's statement. Proof: reduction of order,
  `H_f ∝ H_s ∫_ξ^∞ e^{-εΦ}/H_s²`, with a Laplace-type tail estimate (`laplace_tail`).
- **Prop. 3(1)** (`prop3_selected`): the selected problem `H(0) = 1`, `H = o(x^{-μ})` has a
  solution iff `H_f(0) ≠ 0`, and the solution is then unique, `H_sel = H_f/H_f(0)`.
- **Prop. 3(2), (3)** (`prop3_truncation`, `prop3_nusselt`): if `H_f(0) ≠ 0`, then for large `L`
  the problem on `[0, L]` with `H(0) = 1`, `H(L) = C x_L^{-μ}` has exactly one solution. These
  solutions converge in `C¹` on every `[0, T]` to `H_sel + C(H_s - H_s(0)H_sel)`, and `Nu_L`
  converges. If `H_f(0) = 0` and `C = 0`, then `|H_L'(0)| → ∞` (`prop3_resonance`).
- The infrastructure needed: uniqueness for linear second-order equations
  (`GlobalODE.linear_second_order_unique`); Abel's identity in the form that the Wronskian vanishes
  nowhere if it is nonzero at `0` (`wronskian_ne_zero`); solutions with data prescribed at any point
  (`FastMode.exists_sol_at`).

### Proposition 5(1),(2) for every `S` and `0 ≤ μ < 2`: `ShiftedSelected.lean`, `CriticalValue.lean`
- `hermiteH ν z = 2(zK_{-ν}(z) + K_{1-ν}(z))/Γ(1-ν)` for `ν < 1`, with `K_s(z) = ∫₀^∞ t^s e^{-t²-2tz}dt`.
  For `ν < 0` this is the standard representation `Γ(-ν)⁻¹∫₀^∞ t^{-ν-1}e^{-t²-2tz}dt`
  (`hermiteH_of_neg`). For `0 ≤ ν < 1` it is the recurrence `H_ν = 2zH_{ν-1} - H_{ν-1}'`.
- `prop5_selected` (`0 ≤ μ < 1`, any `S`): the selected solution is
  `e^{-σ²((ξ+S)²-S²)}K_{-μ}(σ(ξ+S))/K_{-μ}(σS)`, `σ = √(ε/2)`, and it is unique. Its Nusselt number
  is `Nu_* = D[εS - √(2ε)νH_{ν-1}(x_S)/H_ν(x_S)]` with `ν = μ - 1`, exactly the paper's formula.
- `prop5_selected_ge_one` (`1 ≤ μ < 2`, any `S`): the selected problem is solvable iff
  `H_ν(x_S) ≠ 0`. It then has the paper's solution and Nusselt formula. The fast solution is the
  derivative of the fast solution for `μ - 1`.
- `prop5_S0_ge_one`: at `S = 0`, for `1 < μ < 2`, `Nu_*` *is* the closed form
  `√(2A₅PrD)Γ(1-μ/2)/Γ((1-μ)/2)`, and it is `0` at `μ = 1`. With `NuStar_neg`, this proves
  `Nu_* < 0` on `(1, 2)` for the selected solution itself.
- `prop5_positive`: for `S ≥ 0` and `0 ≤ μ < 2`, `H_sel > 0` (the paper states this for `S = 0`).
- `prop5_resonance_two`: at `S = 0`, `μ = 2`, the fast solution is `ξe^{-εξ²/2}` and vanishes at
  the wall. So the selected problem has no solution and truncations diverge: `μ_c = 2` is the first
  resonance. The identification of resonances with the eigenvalues `q_k` of `T` (Prop. 4) is not
  formalized.

## Faithfulness: deviations from the paper's statements
Every deviation is a **weakening of hypotheses** (a more general theorem) or the explicit
statement of an implicit physical assumption. No conclusion was weakened.

| Item | Paper hypothesis | Formal hypothesis |
|---|---|---|
| Prop. 1 | `F(0) ≥ 0`, `F' ≥ 0`, `F' ≢ 0` | `F` continuous, nondecreasing, non-constant on `[0,∞)`, `F(0) ≥ 0` (implied by the paper's) |
| Prop. 1 | implicit | `A₅Pr > 0`, `A₆ > 0`; classical solution (`H, H'` differentiable on `[0,∞)`) |
| Lemma 1 | `c, h₀ ∈ C¹` | `c, h₀` continuous, `h₀/c` differentiable; `y` differentiable |
| Lemma 2 | `m` continuous | no continuity of `m` needed |
| Prop. 2(a), decay | `F = ξ + δ + r`, `\|r\| + \|r'\| ≤ Ke^{-cξ}` | only `F/ξ → 1`, `F' → 1` |
| Prop. 2(c) | `F ∈ C¹` | `F` differentiable; `ε, κ > 0` explicit |
| Prop. 2(b) | `F ∈ C²[0,∞)`, `F∞ > 0` | `F` continuous on `[0,∞)`, `C²` on `(0,∞)`; `F∞ > 0` not needed; "nontrivial" means `H ≢ 0` on `(0,∞)` |
| Prop. 2, families | `F` as in (a)–(c) | in addition `F` continuous on `[0,∞)` (needed for existence from `ξ = 0`) |
| Prop. 6(b) | `F' → 1`, `F'' → 0` | `F' → 1` only (`F'' → 0` is not needed) |
| Prop. 7 | `B ≥ 0` | not needed (any `B`); `D > 0` and `A₅Pr > 0` made explicit |
| Props. 6–7 | equations on `[0,∞)` | equations required only on `(0,∞)` |
| Prop. 2(a) modes, Prop. 3 | `F ∈ C¹[0,∞)`, `\|r\| + \|r'\| ≤ Ke^{-cξ}` | `F` continuous on `[0,∞)`, differentiable on `(0,∞)`, `F' → 1`, `r = O(ξ⁻¹)`; any real `μ`. For the Gaussian form of `H_f`, `r ∈ L¹(0,∞)` |
| Prop. 3(2),(3) | "the solutions `H_L` exist for large `L`" | existence *and uniqueness* for large `L`; convergence in `C¹` on each `[0, T]` |
| Prop. 3(2), resonant case | "they do not converge" | `\|H_L'(0)\| → ∞` (for `C = 0`, as in the paper) |
| Prop. 5(1) | `H_ν` "the Hermite function", whenever `H_ν(x_S) ≠ 0` | `0 ≤ μ < 2` (`ν < 1`), `H_ν` defined explicitly (`hermiteH`); any `S ∈ ℝ` |
| Prop. 5(2), positivity | `S = 0`, `0 ≤ μ < 2` | `S ≥ 0`, `0 ≤ μ < 2` |

The formal statements use exactly the paper's equations; for example `prop7_curved` uses
`D(H'' + H'/R) + A₃BrM F'² + (A₁A₆/A₂)(AF' + BH) + A₅Pr(κ/R)FH' = 0`.

## Independent verification of the mathematics
While formalizing, every proof in the scope above was re-derived. No errors were found in the
formalized results. Some of the paper's hypotheses turned out to be unnecessary for the stated
conclusions: `B ≥ 0` in Prop. 7, `F'' → 0` in Prop. 6(b), `F∞ > 0` in Prop. 2(b), and the
exponential approach of `F` to `ξ + δ` for the decay part of Prop. 2(a). The symbolic identities
of Section 4 and Obs. 4 agree with `results/data/symbolic_*.txt`.

## Limitations: what is not formalized, and why
| Result | Status | Obstacle |
|---|---|---|
| Prop. 2(a), Kummer basis `E, O` for `F = ξ` and the vanishing of their slow components | not formalized | Kummer functions are not in Mathlib; the mode structure itself is proved without them |
| Prop. 4 (start-up selection): discreteness and simplicity of the spectrum of `T`, the identification of eigenvalues with `H_f(0) = 0`, convergence of the start-up problem, the sign identity | not formalized | needs self-adjoint operators on `L²`, compact resolvents (Rellich), and parabolic evolution, none of which are in Mathlib. The ODE facts the paper uses (positivity for `μ < 2` at `S ≥ 0`, first resonance `μ = 2` at `S = 0`) are proved (`prop5_positive`, `prop5_resonance_two`) |
| Prop. 5(1), (2) for `μ ≥ 2`, and the sign change of `H_sel` for `μ > 2` | not formalized | Hermite functions of order `ν ≥ 1` (the recurrence can be iterated; the sign change needs Prop. 4 or a zero count of `H_ν`) |
| Remark 2 (curved geometries, Levinson's theorem) | not formalized | a remark, not a proposition; needs Levinson's theorem |
| Prop. 5(3), numerical values `μ* = 0.3967, 0.3198, 0.2546` | not formalized | rigorous numerical evaluation of `ψ` |
| Cor. 2 for `S > 0` (`Q_μ > 0`) | **open** | the paper offers numerical evidence only; no proof exists |
| Prop. 6, existence for `M > 0` | **open** | stated as open in the paper |
| Numerical tables and benchmarks | out of scope | computations, not theorems |

## Significance
The formalized results cover every unconditional theorem of the paper except Proposition 4,
which rests on spectral theory and parabolic evolution, and the Kummer-function remarks:
- the slow and fast modes for a general drift, and Proposition 3 in full (Props. 2(a), 3);
- the exact selected solution for every `S` and `0 ≤ μ < 2`, with the paper's Hermite formula
  for `Nu_*`, positivity, and the first resonance `μ_c = 2` (Prop. 5(1), (2));
- the source-free sensitivity bound and its finite-difference form (Prop. 1, Cor. 1);
- the dilute-order orientation criterion and the closure observations (Section 4);
- decay of every solution and the resulting non-uniqueness of the source problem (Prop. 2,
  all cases);
- the selected problem for `F = ξ`: existence, uniqueness, convergence of truncations, the explicit
  solution and its conductivity-reversal threshold (Props. 3(1)-(2), 5 for `S = 0`,
  Cor. 2 at `S = 0`);
- pressure elimination and the far-field inconsistency theorems (Obs. 4, Props. 6, 7).

Several pieces of general mathematics were developed along the way. Global existence for
time-dependent Lipschitz and linear ODEs (`GlobalODE.lean`) has been rewritten as a Mathlib
contribution (`Upstream/`, `UPSTREAM.md`). The real digamma theory (`Digamma.lean`) overlaps an
open Mathlib PR. `CONTRIBUTIONS.md` lists every strengthening, weakened hypothesis and new proof. The asymptotic tools (`AsymptoticComparison.lean`,
`ModeBounds.lean`, `FlatDecay.lean`) are also stated independently of the physical problem.
