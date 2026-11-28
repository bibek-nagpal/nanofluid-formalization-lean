# Lean 4 formalization of *Reliability of particle-shape rankings in nanofluid boundary-layer models*

This directory contains a machine-checked formalization (Lean 4 + Mathlib) of the main
theorems of the paper (`paper/main.tex` in the companion research repository [`nanofluid-boundary-layer-analysis`](https://github.com/bibek-nagpal/nanofluid-boundary-layer-analysis)). All proofs are complete: no `sorry`, `admit` or added axioms.
Every headline theorem depends only on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), as `scripts/Audit.lean` checks.

## Reproducing

```
cd formalization
lake exe cache get          # prebuilt Mathlib (Lean v4.36.0, Mathlib v4.36.0)
lake build                  # builds all of NanofluidFormal
lake build Upstream Solution     # Mathlib candidate; Palomar solution (proves Challenge.lean)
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
  resonance.

### Proposition 5(1),(2) for every `μ ≥ 0`: `HermiteAll.lean`
**Hermite functions of every real order** (`hermite ν z`).
- Below order `1`, `hermite` is the integral representation `hermiteH`.
- Above that it is defined by the three-term recurrence `H_{ν+1} = 2zH_ν - 2νH_{ν-1}`. The sequence
  `hseq ν₀ z k = H_{ν₀-2+k}`, `ν₀ ∈ [0, 1)`, starts from the integral representation, and
  `hermite_eq_hseq` reads off the right entry.

Properties:
- the recurrence holds for the integral representation itself (`hermiteH_rec`), so the two
  definitions agree;
- `H_ν' = 2νH_{ν-1}` for every order (`hasDerivAt_hermiteH`, `hasDerivAt_hseq`);
- `H_ν(0) = 2^ν√π/Γ((1-ν)/2)` for every real `ν` (`hermite_zero`), by Legendre's duplication
  formula and the recurrence.

**Results.**
- `isSol_E`, `fast_E`: `e^{-σ²(ξ+S)²}H_{μ-1}(σ(ξ+S))` is a nontrivial fast solution for every
  `μ ≥ 0`. The step `μ → μ + 1` is the derivative trick: the derivative of a fast solution for `μ` is
  a fast solution for `μ + 1`.
- `prop5_selected_all` (every `μ ≥ 0`, every `S`): the selected problem is solvable iff
  `H_{μ-1}(x_S) ≠ 0`. It is then unique,
  `H_sel = e^{-σ²((ξ+S)²-S²)}H_{μ-1}(σ(ξ+S))/H_{μ-1}(x_S)`, and
  `Nu_* = D[εS - √(2ε)νH_{ν-1}(x_S)/H_ν(x_S)]`. This is the paper's Prop. 5(1) without restriction.
- `prop5_S0_all` (`S = 0`, every `μ ≥ 0`): the selected problem is solvable iff
  `μ ∉ {2, 4, 6, …}` (so `q_k = 2kε`). Off the resonances, `Nu_* = √(2cD)Γ(1-μ/2)/Γ((1-μ)/2)`. In
  particular `Nu_* = 0` at every odd `μ`, which the paper does not mention.

### Proposition 4 (start-up selection), stationary part: `StartupSpectral.lean`
The paper's operator `T` on `L²` is unitarily equivalent to `-(∂² + εF∂)` on `L²_ρ`, with
`ρ = e^{εΦ}`, `Φ = ∫₀^ξ F`. Eigenvalues are defined directly in `L²_ρ` (`IsEigen`): `q = εμ`
admits a solution with `φ(0) = 0`, `φ'(0) ≠ 0` and `∫₀^∞ρφ² < ∞`. Hypotheses on `F`: `Drift`, as in
Prop. 3.
- `Phi_lower`, `decay`: `Φ(ξ) ≥ ξ²/2 + (δ-1)ξ + C`. Hence `x^a e^{-εΦ} ≤ e^{-ξ}` for large `ξ`,
  for every `a`.
- `fast_mem`: `H_f ∈ L²_ρ`. `slow_not_mem`: a solution with nonzero slow amplitude is not in
  `L²_ρ`, because `ρH²` stays bounded below.
- `prop4_eigen` (**eigenvalues**): `q` is an eigenvalue iff `H_f(0) = 0`, and every eigenfunction is a
  multiple of `H_f`, so eigenvalues are simple. This is the paper's identification
  "`q = q_k` exactly when `H_f(0) = 0`".
- `prop4_ground` (**Prop. 4(2), (3), stationary part**). Suppose `q₁ = εμ₁` has a positive
  eigenfunction `φ₁` (`GroundState`). Then:
  - `q₁` is the lowest eigenvalue;
  - for `q < q₁` the selected problem has a solution, and `H_sel > 0` on `[0, ∞)`;
  - for `q > q₁` every selected solution takes negative values;
  - `⟨H_sel, φ₁⟩_ρ = φ₁'(0)/(q₁ - q)`.

  These are the paper's arguments from the identity `(ρ(φ₁'H - φ₁H'))' = (q - q₁)ρφ₁H`
  (`hasDerivAt_W`), with boundary terms controlled by the fast asymptotics (`W_tendsto`). The
  "largest zero" argument is `pos_of_lt`, and the argument at `0` is `neg_of_gt`.
- `prop4_S0` (`F = ξ`): the eigenvalues are exactly `q_k = 2kε`. `ξe^{-εξ²/2}` is a positive ground
  state with `q₁ = 2ε`, and **for every `μ > 2` every selected solution changes sign**. This is the
  sign-change statement of Prop. 5(2).

### Proposition 4 (start-up selection), time-dependent part: `StartupEvolution.lean`
- `IsSol.toSturm`: the stationary equation is the Sturm–Liouville equation
  `(ρH')' + εμρH = 0`, with quasi-derivative `ρH'`.
- `spectral_gap` (**spectral gap**): for a positive ground state with `q₁ = εμ₁`,
  `εμ₁ ∫₀ᴸ ρG² ≤ ∫₀ᴸ ρG'²` for every `L > 0` and every `C¹` function `G` with
  `G(0) = G(L) = 0`. The proof is Picone's inequality (`ODE.integral_quadratic_nonneg`,
  `Upstream/…/PiconeInequality.lean`), so no spectral theory is needed.
- `IsHeatSolOn`: classical solutions of `G_t = G'' + εFG' + εμG` on `(0, ∞) × [0, L]` with
  Dirichlet conditions for `t > 0`. Regularity is the classical one: `C²` in `ξ`, `C¹` in `t`, and
  joint continuity of `G` and `G_t`, all for `t > 0` only.
- `energy_deriv_eq`, `hasDerivAt_energy`, `continuousOn_energy`: `E(t) = ∫₀ᴸ ρG(t)²` is continuous
  on `(0, ∞)` and satisfies `E' = -2∫₀ᴸ ρG_ξ² + 2εμE`. This uses differentiation under the
  integral sign and integration by parts.
- `energy_decay` (**Prop. 4(1), rate**): if `E(t) → E₀` as `t → 0⁺`, then
  `E(t) ≤ e^{-2(q₁-q)t} E₀` for `t > 0`.
- `prop4_startup`: for the cold start-up problem on `[0, L]` (`H(t,0) = 1`, `H(t,L) = 0` for
  `t > 0`, and `∫₀ᴸ ρH(t)² → 0` as `t → 0⁺`), `‖H(t) - H_L‖²_ρ ≤ e^{-2(q₁-q)t}‖H_L‖²_ρ` for `t > 0`,
  where `H_L` is the stationary truncated solution. The rate does not depend on `L`, and
  `H_L → H_sel` by `prop3_truncation`. `tendsto_pairing_zero` and `tendsto_energy_sub` turn the
  initial condition into `‖H(t) - H_L‖²_ρ → ‖H_L‖²_ρ`.
- `prop5_startup_S0`: for `F = ξ` the bound holds with `q₁ = 2ε`. For `μ < 2` the cold start-up
  converges, which is the start-up statement of Prop. 5(2).

**Correction (2026-11-27).** An earlier version of these theorems assumed `H` continuous on
`[0, ∞) × [0, L]` with `H(t, 0) = 1` for `t ≥ 0` and `H(0, ξ) = 0`. These hypotheses contradict each
other at the corner `(0, 0)` (`H(0, 0)` would be both `1` and `0`), so no function satisfied them
and the theorems were vacuously true. The present version fixes this. It poses the equation, the
boundary conditions and all regularity for `t > 0` only. It imposes the cold initial state as an
`L²_ρ` trace, `∫₀ᴸ ρH(t)² → 0`, which is the sense the paper uses ("posed in `L²_ρ`"). The same
correction applies to `prop4_growth` and to part 4 of `prop4_general`.

### Existence of the ground state; Proposition 4 for a general drift: `GroundStateExistence.lean`
The paper takes the lowest eigenvalue `q₁` and its positive eigenfunction from discreteness of the
spectrum of `T`. Here they are constructed by shooting.
- `dsol F ε μ`: the solution with `y(0) = 0`, `y'(0) = 1`. Let `μ₁ = inf S`, where `S` is the set
  of `μ` for which `y_μ` vanishes in `(0, ∞)`.
- `exists_zero_of_large`: `S` is nonempty. For large `μ`, `y_μ` vanishes in `[1, 2]`, by the
  Sturm–Picone theorem against `sin`; only `P₂ = ρ` and `Q₂ = εμρ` need to be continuous.
- `no_zero_of_nonpos`: no `μ ≤ 0` lies in `S` (nonoscillation for `Q ≤ 0`).
- `sol_close`, `dsol_close`: continuous dependence of `y_μ` on `μ`, uniformly on `[0, T]`
  (Grönwall for `(y_μ - y_{μ₀})² + (y_μ' - y_{μ₀}')²`).
- `Drift.setup_unif`, `two_scale_tail`, `pos_of_tail`: the slow-mode estimates of `SlowMode.lean`
  hold with constants uniform in `|μ| ≤ R`, and with a pointwise tail bound
  `|w(x) - w(X)| ≤ |V(X)| + 2BM/X` for `x ≥ X`. So a solution whose slow variable dominates at `X`
  stays positive on `[X, ∞)`.
- `exists_groundState`: `y_{μ₁}` is a positive ground state, with `μ₁ > 0`. The argument has four
  steps:
  - `y_{μ₁} ≥ 0` as a limit of positive `y_μ` with `μ < μ₁`;
  - `y_{μ₁} > 0`, because zeros are simple;
  - if the slow amplitude of `y_{μ₁}` were positive, the uniform tail bound and continuous
    dependence would make `y_μ > 0` for all `μ` near `μ₁`, contradicting `μ₁ = inf S`;
  - `μ₁ ≠ 0`, because `y_0` is increasing.
- `prop4_general` (**Proposition 4 for a general drift, unconditional**), with `q₁ = εμ₁ > 0`:
  - `q₁` is the lowest eigenvalue, with a positive eigenfunction;
  - `H_sel > 0` for `q < q₁`, and every selected solution changes sign for `q > q₁`;
  - the cold start-up on `[0, L]` converges at rate `e^{-(q₁-q)t}`, uniformly in `L`.

### Proposition 4, the spectrum for a general drift: `Spectrum.lean`
The paper deduces "`T` has purely discrete, simple spectrum `q₁ < q₂ < ⋯`" from a compact embedding.
Here the eigenvalue structure is proved by Sturm oscillation theory, for every drift satisfying
`Drift`.
- `zero_count_bound`: solutions with `μ ≤ M` have at most `N(M)` zeros in `(0, ∞)`. Where
  `εF ≥ 1 + εM`, the positive function `e^{-ξ}` solves a comparison equation with a larger
  potential, which allows at most one zero. On `[0, X]`, Sturm–Picone comparison against `sin`
  keeps consecutive zeros `π/m` apart.
- `zeros_card_lt` (oscillation): for eigenvalues `μ < μ'` the eigenfunction for `μ'` has strictly
  more zeros. Sturm comparison handles each gap, and a Wronskian argument with `W → 0` handles
  the last, unbounded gap.
- `eigen_finite_below`: only finitely many eigenvalues lie below any bound.
- `Zc_mono`, `exists_Zc_ge`, `tail_near`, `Zc_locally_const`: the zero count `Z(μ)` of the shooting
  solution `y_μ` (`y(0) = 0`, `y'(0) = 1`) is nondecreasing and unbounded. It is locally constant
  near every `μ₀` where `y_{μ₀}` is not fast, by uniform far-field positivity and a `C¹` window
  argument around simple zeros.
- `muK_eigen`, `muK_unbounded`, `eigen_infinite`: each `μ_k = inf {μ : Z(μ) ≥ k}` is an eigenvalue,
  and `μ_k → ∞`. So there are infinitely many eigenvalues.
- `prop4_spectrum` (**Prop. 4, the spectrum**): the eigenvalues form an infinite sequence
  `q₁ < q₂ < ⋯ → ∞` without finite accumulation points. The least eigenvalue has a positive
  eigenfunction, every eigenvalue is simple, and zero counts increase strictly along the sequence.

### Proposition 4(3), growth for `q > q₁`: `StartupGrowth.lean`
- `exists_zero_of_lt`: if `y_μ` vanishes at `ξ > 0` and `μ < μ'`, then `y_{μ'}` vanishes in
  `(0, ξ)` (Sturm comparison). So the set of oscillating parameters is upward closed.
- `truncGround`: the Dirichlet ground state on `[0, L]`, with `μ_L = inf {μ : y_μ` vanishes in
  `(0, L]}`. It satisfies `φ_L(L) = 0` and `φ_L > 0` on `(0, L)`.
- `groundState_le_muL`, `tendsto_muL`: `μ₁ ≤ μ_L` and `μ_L → μ₁`.
- `pairing_evolution`: for every classical solution of the deviation problem on `(0, ∞) × [0, L]`
  whose projection tends to `I₀` as `t → 0⁺`, the projection satisfies exactly
  `⟨G(t), φ_L⟩_ρ = e^{ε(μ-μ_L)t} I₀`. This is proved by two integrations by parts.
- `prop4_growth` (**Prop. 4(3)**): for the cold start-up problem (initial condition in `L²_ρ`),
  `∫₀ᴸ ρ (H(t) - H_L)² ≥ c e^{2ε(μ-μ_L)t}` for `t > 0`, with `c > 0`. The constant comes from
  `⟨H_L, φ_L⟩_ρ = ρ(0)/(ε(μ_L - μ)) ≠ 0` (Wronskian identity) and Cauchy–Schwarz. The initial
  projection of the deviation is `-⟨H_L, φ_L⟩_ρ` by `tendsto_pairing_zero`. With
  `μ_L → μ₁`: for `q > q₁` and large `L`, the deviation grows at an exponential rate approaching
  `2(q - q₁)`.

### The heat kernel on the half-line: `HeatKernel.lean`
General results, independent of the paper. `K(τ, z) = (4πτ)^{-1/2} e^{-z²/(4τ)}` is the
Gauss–Weierstrass kernel. `D(τ, x, y) = K(τ, x-y) - K(τ, x+y)` is the Dirichlet kernel of
`(0, ∞)`, by the method of images. `heatDir g τ x = ∫_{y>0} D(τ, x, y) g(y) dy`.
- `hasDerivAt_K_comp`: along any curve `(τ(s), z(s))` with `τ > 0`, `K` has derivative
  `K_zz τ' + K_z z'`. In particular `K_τ = K_zz`, so the heat equation holds for the kernel by
  construction.
- `kernel_bound`, `hasDerivAt_integral_Ioi`: Gaussian bounds `C(1+y²)e^{-y²/(8b)}` for `K`, `K_z`,
  `K_zz`, uniform for `τ ∈ [a, b]` and bounded shifts. They justify differentiating `heatDir` under
  the integral sign.
- `D_nonneg`, `D_le`: `0 ≤ D(τ, x, y) ≤ (4πτ)^{-1/2} xy/τ` for `x, y ≥ 0`. This follows from
  `D = K(τ, x-y)(1 - e^{-xy/τ})`.
- `abs_heatDir_le_sup`: `|heatDir g τ x| ≤ sup |g|`. `abs_heatDir_le`: decay
  `|heatDir g τ x| ≤ (4πτ)^{-1/2}(x/τ) ∫|y g(y)|`.
- `tendsto_heatDir_trace` (**initial trace**): `heatDir g τ x → g(x₀)` as `τ → 0⁺`, `x → x₀ > 0`.
  The proof rescales, `∫ K(τ, x-y) h(y) dy = ∫ K(1, u) h(x - √τ u) du` (`integral_K_mul`), and then
  uses dominated convergence.
- `tendsto_heatDir_asymp` (**large-time asymptotics**): if `x/√τ → c`, then
  `(τ^{3/2}/x) heatDir g τ x → e^{-c²/4}(4π)^{-1/2} ∫ y g(y)`.
- `abs_Dx_le`, `abs_integral_Dx_le`: the gradient bound `|∂_x D(τ, x, y)| ≤ (4πτ)^{-1/2} y/τ`.
- `gauss_combine`, `abs_heatDir_le_gauss` (**Gaussian decay**): if `|g(y)| ≤ B e^{-ay²}` and
  `0 ≤ θ < 1`, then `|heatDir g τ x| ≤ (4πτ)^{-1/2}(x/τ) B c_θ e^{-θax²/(1+4aτ)}`.

### Proposition 4 on the half-line for `F = ξ`, existence: `StartupExplicit.lean`
In the variables `x = ξ e^{εt}`, `τ = (e^{2εt} - 1)/(2ε)`, the operator `∂_t - ∂_ξ² - εξ∂_ξ`
becomes the heat operator. So the deviation from `H_sel` is a half-line heat solution in disguise.
- `hasDerivAt_U_x`, `hasDerivAt_U_xx`, `hasDerivAt_U_t`: `U(t, ξ) = heatDir g (τ(t)) (ξ e^{εt})`
  is a classical solution of `U_t = U_ξξ + εξU_ξ` for `t > 0`, with `U(t, 0) = 0`.
- `startup_exists` (**existence for (4.4)**): `H = H_sel + e^{qt} U` with `g = -H_sel` is a
  classical solution on `(0, ∞) × [0, ∞)` with `H(t, 0) = 1`. Its initial state is cold:
  `H(t, ξ) → 0` as `t → 0⁺` for `ξ > 0`, and `∫₀ᴸ ρH(t)² → 0` for every `L`.
- `moment_gsel`: `∫₀^∞ y H_sel(y) dy = 1/(ε(2 - μ))`. This is `⟨H_sel, φ₁⟩_ρ` with `ρφ₁ = ξ`, by
  `inner_eq`.
- `startup_rate` (**Prop. 4(1), Prop. 5(2)**): `|H(t, ξ) - H_sel(ξ)| ≤ C ξ e^{-(q₁ - q)t}` for
  `t ≥ ln 2/(2ε)`, with `q₁ = 2ε`. The bound is pointwise and uniform on compact sets.
- `startup_rate_deriv` (**`C¹` convergence**): `|∂_ξH(t, ξ) - H_sel'(ξ)| ≤ C e^{-(q₁ - q)t}`,
  uniformly in `ξ`. It rests on the gradient bound `|∂_x D(τ, x, y)| ≤ (4πτ)^{-1/2} y/τ`
  (`Heat.abs_Dx_le`, mean value theorem). At `ξ = 0` this is `Nu(t) → Nu_sel`.
- `gsel_gauss`, `startup_gauss`: `|H_sel(y)| ≤ B e^{-3εy²/8}`. Hence
  `|H(t, ξ) - H_sel(ξ)| ≤ C ξ e^{-(q₁-q)t} e^{-9εξ²/32}`, by `Heat.abs_heatDir_le_gauss` (completing
  the square, `(x-y)²/(4τ) + ay² ≥ ax²/(1+4aτ)`).
- `startup_L2`, `startup_L2_lower` (**Prop. 4(1) in `L²_ρ(0, ∞)`, sharp**): `H(t) - H_sel ∈ L²_ρ` and
  `c e^{-2(q₁-q)t} ≤ ‖H(t) - H_sel‖²_ρ ≤ C e^{-2(q₁-q)t}` for large `t`. The lower bound comes from
  dominated convergence on `[0, 1]` and the exact profile.
- `startup_asymp` (**Prop. 4(3)**): `e^{(q₁-q)t}(H(t, ξ) - H_sel(ξ)) → κ ξ e^{-εξ²/2}` with
  `κ = -(4π)^{-1/2}(2ε)^{3/2}/(ε(2-μ)) ≠ 0`. The limit profile is the ground state `φ₁`.
- `prop4_halfline_S0` (**Prop. 4 on the half-line, unconditional for `F = ξ`**): for every
  non-resonant `μ ≥ 0`, `H_sel` exists and the start-up problem has a classical solution with
  all of the above. If `q < q₁` it converges to `H_sel` at every `ξ ≥ 0`. If `q > q₁`,
  `|H(t, ξ) - H_sel(ξ)| → ∞` at every `ξ > 0`, exponentially at the rate `q - q₁`.

Compared with the paper: the paper states convergence "in `L²_ρ` and in `C¹` on compact sets" at
the rate `e^{-(q₁-q)t}`, and growth of `‖H(t) - H_sel‖_ρ` like `e^{(q-q₁)t}` for `q > q₁`. All of
these are proved for `F = ξ`. They are also sharpened: there are two-sided `L²_ρ` bounds, and the
exact asymptotic profile is identified. The solution is constructed explicitly rather than by
semigroup theory. Uniqueness in the corresponding classical class is proved in `Uniqueness.lean`
(`prop4_S0_wellposed`), so these statements hold for every solution of (4.4) in that class.

### Uniqueness and well-posedness of the start-up problem: `Uniqueness.lean`
The paper poses (4.4) in `L²_ρ` and speaks of "the" solution. The classical counterpart is
`StartupClass F ε μ H`. It consists of the classical solutions on `(0, ∞) × [0, ∞)` (`IsHalfSol`:
`C²` in `ξ`, `C¹` in `t`, `H` and `H_t` locally bounded, `H_t(t, ·)` measurable; no joint
continuity) with `H(t, 0) = 1`, `∫₀ᴸ ρH(t)² → 0` as `t → 0⁺` for every `L`, and `H(t)` bounded in
`L²_ρ(0, ∞)` on bounded time intervals.
- `cutE`, `hasDerivAt_cutE`, `cutE_deriv_le`: the cut-off energy `E_L = ∫₀^{2L} ρφ_L²G²`,
  `φ_L = 1 - (ξ/2L)²`. Integration by parts and Young's inequality give
  `E_L' ≤ 2εμE_L + (2/L²)∫₀^{2L}ρG²`. The cut-off removes the boundary term at infinity, so no decay
  of `G_ξ` is needed.
- `halfline_unique` (**uniqueness, general drift**): a solution with zero boundary value, zero
  initial trace and bounded `L²_ρ` norm vanishes. The proof gives `E_L(t) ≤ e^{2εμt}·C t/L²` and
  lets `L → ∞`.
- `startup_class_unique`: two members of the start-up class coincide. This holds for every
  continuous drift, not only `F = ξ`.
- `abs_heatDir_le_unif`, `Hst_isHalfSol`, `Hst_bdd`, `Hst_mem`: for `F = ξ` the explicit solution
  belongs to the class. The key estimate is a Gaussian bound uniform as `t → 0⁺`,
  `|heatDir g τ x| ≤ 2B e^{-(3/4)ax²/(1+4aτ)}`.
- `prop4_S0_wellposed` (**Prop. 4 for `F = ξ`, well-posed**): the class is nonempty and its
  members coincide. Every member satisfies the pointwise rate, the two-sided `L²_ρ(0, ∞)` bounds
  and the exact asymptotic profile.

### Prop. 5: the numerical values, `NuNumeric.lean`, `MuStarNumeric.lean`
- `NuStar_five_halves_eq`, `Gamma_quarter_bounds`, `NuStar_five_halves`, `prop5_example`
  (**Prop. 5(2), "`Nu_* = 1.434` at `μ = 2.5`, `ε = D = 1`"**). The value is
  `Nu_* = √2 Γ(-1/4)/Γ(-3/4) = 6π/Γ(1/4)²`, by the recurrence and the reflection formula.
  `Γ(1/4)` is enclosed by the Bohr–Mollerup log-convexity bounds
  `Γ(n)(n-1)^x ≤ Γ(n+x) ≤ Γ(n)n^x` with `n = 2401 = 7⁴`, `x = 1/4`. The result is
  `1.4338 < Nu_* < 1.4342`, and the selected solution at this `μ` takes negative values.
- `halfShift_bounds`, `gfun_bounds`, `prop5_3_values` (**Prop. 5(3), "`μ* = 0.3967, 0.3198, 0.2546`"**).
  `ψ(b+½) - ψ(b) = Σ 1/(2(b+k)(b+k+½))` is bracketed with explicit telescoping tail bounds. The
  roots of `g = A₆/D` for `A₆/D = 1, 0.7, 0.5` lie in `(0.39665, 0.39675)`, `(0.31975, 0.31985)`
  and `(0.25455, 0.25465)`, so they round to the stated values.
- The final comparisons between integers or rationals with thousands of digits are checked by the
  Lean kernel (`decide +kernel`). This is ordinary kernel reduction: `native_decide` and
  `Lean.ofReduceBool` are not used, and the axiom audit shows only the standard axioms.

### Remark 2 (constant drift): `StartupConstant.lean`
For `H_t = H'' + bH' + qH` the substitution `H = e^{-bξ/2}e^{-(b²/4-q)t}v` gives the heat equation
on the half-line with the same Dirichlet condition. With `s = √(b²/4 - q)`, the fast mode is
`H_f = e^{-(b/2+s)ξ}`.
- `Heat.hasDerivAt_heatDir_x`, `_xx`, `_t`: `heatDir g` is a classical solution of `v_τ = v_xx`.
- `constant_exists`: for `q ≤ b²/4`, `H = H_f + e^{-bξ/2}e^{-s²t} heatDir g` with `g = -e^{-sy}` is a
  classical solution of the start-up problem for `t > 0`. It has `H(t, 0) = 1` and `H(t, ξ) → 0` as
  `t → 0⁺` for every `ξ > 0`.
- `constant_rate` (**Remark 2**): for `q < b²/4`,
  `|H(t, ξ) - H_f(ξ)| ≤ C ξ e^{-bξ/2} e^{-(b²/4-q)t}` for `t ≥ 1`. So the cold start-up converges
  exponentially to the fast mode. The sign of `b` is not needed. Not formalized: the statement for
  `q > b²/4` that no stationary solution is exponentially stable, which concerns the continuous
  spectrum.

### Proposition 2(a), Kummer basis for `F = ξ`: `KummerBasis.lean`
- `kummer a b z = Σ (a)_n/((b)_n n!) zⁿ` for `b > 0`. It is entire (`kc_entire`, ratio test), and the
  series can be differentiated termwise (`hasDerivAt_psum`, via `hasDerivAt_tsum_of_isPreconnected`).
  Kummer's equation `zM'' + (b-z)M' - aM = 0` holds (`kummer_ode`), proved by comparing
  coefficients.
- `kummer_basis`: `E = M(μ/2, 1/2, -X)` and `O = ξM((μ+1)/2, 3/2, -X)`, with `X = εξ²/2`, solve the
  equation with `E(0) = 1, E'(0) = 0, O(0) = 0, O'(0) = 1`. So every solution is
  `H(0)E + H'(0)O`.
- `kummer_slow` (`μ ≥ 0`): the slow component of `E` vanishes iff `μ ∈ {1, 3, 5, …}`, and that of `O`
  iff `μ ∈ {2, 4, 6, …}`, as the paper states. The proof compares the data at `0` with the explicit
  fast solution, using `H_ν(0) = 2^ν√π/Γ((1-ν)/2)`.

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
| Prop. 5(1) | `H_ν` "the Hermite function", whenever `H_ν(x_S) ≠ 0` | every `μ ≥ 0`, any `S ∈ ℝ`; `H_ν` defined explicitly (`hermite`: integral representation for `ν < 1`, three-term recurrence above) |
| Prop. 5(2), positivity | `S = 0`, `0 ≤ μ < 2` | `S ≥ 0`, `0 ≤ μ < 2` |
| Prop. 4, eigenvalues | spectrum of `T = -d²/dξ² + V` on `L²(0,∞)`, Dirichlet | eigenvalues defined as `L²_ρ` Dirichlet eigenvalues of the ODE (`IsEigen`). This is equivalent through the unitary map `H ↦ e^{εΦ/2}H`, which is not itself formalized |
| Prop. 4(2),(3) | `q₁` the lowest eigenvalue of `T`, `φ₁ > 0` (spectral theory) | `q₁` and `φ₁ > 0` are constructed by shooting for every drift satisfying `Drift` (`exists_groundState`, `prop4_general`); explicitly `q₁ = 2ε`, `φ₁ = ξe^{-εξ²/2}` for `F = ξ` (`prop4_S0`) |
| Prop. 4(1),(3), general drift | the start-up problem on `[0, ∞)` | proved for every classical solution on truncated domains `[0, L]`, uniformly in `L`. The existence of such solutions is assumed, not proved. For `F = ξ` the half-line problem is solved explicitly (`prop4_halfline_S0`) |
| Prop. 4(3) | "`H_sel` changes sign" | every selected solution takes a negative value on `(0,∞)` |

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
| Prop. 4: "`T` has purely discrete, simple spectrum `q₁ < q₂ < ⋯`" | **formalized in ODE form** | `prop4_spectrum`: the Dirichlet `L²_ρ` eigenvalues form an infinite sequence `q₁ < q₂ < ⋯ → ∞` without finite accumulation points. All are simple, and the least has a positive eigenfunction. The proof uses Sturm oscillation theory. Not formalized: the operator `T` itself (self-adjointness, the unitary map `H ↦ e^{εΦ/2}H`, absence of continuous spectrum). These are operator-theoretic reformulations; no conclusion of the paper depends on them |
| Prop. 4(1): convergence of the start-up problem at rate `e^{-(q₁-q)t}` | **formalized for `F = ξ` on the half-line; for a general drift on truncated domains** | for `F = ξ` a classical solution of (4.4) on `[0, ∞)` is constructed. It converges in `L²_ρ(0, ∞)` (two-sided bounds) and in `C¹` uniformly, at the sharp rate (`prop4_halfline_S0`). For a general drift the rate is proved for every classical solution on `[0, L]`, uniformly in `L` (`prop4_startup`). Uniqueness in the `L²_ρ`-bounded classical class is proved for every drift (`startup_class_unique`); for `F = ξ` the problem is well-posed (`prop4_S0_wellposed`). Not formalized: existence for a general drift |
| Prop. 4(3): growth like `e^{(q-q₁)t}` for `q > q₁` | **formalized for `F = ξ` on the half-line; for a general drift on truncated domains** | for `F = ξ`: `e^{(q₁-q)t}(H - H_sel) → κφ₁` with `κ ≠ 0`, so the deviation grows like `e^{(q-q₁)t}` at every `ξ > 0` (`startup_asymp`). General drift: `prop4_growth`, `tendsto_muL` on `[0, L]` |
| Prop. 5(2) "`H_sel` is the start-up limit" | **formalized** | `prop4_halfline_S0`: for `0 ≤ μ < 2` the explicit start-up solution converges to `H_sel`; on truncated domains also `prop5_startup_S0` with `prop3_truncation` |
| Prop. 5(2) example `Nu_* = 1.434` at `μ = 2.5` | **formalized** | `prop5_example`: `1.4338 < Nu_* < 1.4342` (rigorous enclosure of `Γ(1/4)`) |
| Remark 1 (curved geometries, Levinson's theorem) | not formalized | a remark, not a proposition; needs Levinson's theorem |
| Prop. 5(3), numerical values `μ* = 0.3967, 0.3198, 0.2546` | **formalized** | `prop5_3_values`: the roots round to the stated four decimals (rigorous series bounds for `ψ`) |
| Cor. 2 for `S > 0` (`Q_μ > 0`) | **open** | the paper offers numerical evidence only; no proof exists |
| Prop. 6, existence for `M > 0` | **open** | stated as open in the paper |
| Numerical tables and benchmarks | out of scope | computations, not theorems |

## Manuscript audit (2026-11-28)
Every numbered statement of the paper (`paper/main.tex`, companion repository) was checked against its formal counterpart.
"Formalized" means proved in Lean with only the standard axioms (`scripts/Audit.lean`), with no
`sorry`, `admit`, added axioms or `native_decide`. The hypotheses differ from the paper only as
the Faithfulness table states.

| Item | Status | Formal counterpart |
|---|---|---|
| Prop. 1, Cor. 1 (sensitivity bound) | formalized | `SensitivityBound.lean`, `SensitivityPaper.lean` |
| Obs. 1–3, orientation criterion (4.1) | formalized | `Closures.lean` |
| Prop. 2(a),(b),(c), Kummer basis, non-uniqueness | formalized | `FlatDecay`, `SlowMode`, `FastMode`, `KummerBasis`, `PropTwoB`, `ModeBounds`, `PropTwoFamily` |
| Prop. 3(1),(2),(3) | formalized | `SelectedGeneral`, `SelectedUniqueness`, `Truncation` |
| Remark 1 (Levinson's theorem, curved geometries) | not formalized | needs Levinson's asymptotic integration theorem |
| Prop. 4, spectrum: discrete, simple, `q₁ < q₂ < ⋯` | formalized (ODE form) | `Spectrum.prop4_spectrum`, `StartupSpectral.prop4_eigen` |
| Prop. 4(1) convergence | formalized for `F = ξ` on `[0, ∞)` (existence, uniqueness, `L²_ρ` and `C¹` rate); for a general drift for every classical solution on `[0, L]` | `Uniqueness.prop4_S0_wellposed`, `StartupExplicit`, `StartupEvolution.prop4_startup` |
| Prop. 4(2) positivity | formalized, general drift | `GroundStateExistence.prop4_general` |
| Prop. 4(3) sign change, growth | sign change for a general drift; growth for `F = ξ` on `[0, ∞)` and for a general drift on `[0, L]` | `prop4_general`, `startup_asymp`, `StartupGrowth.prop4_growth` |
| Paragraph after Prop. 4 (probabilistic representation, `0 ≤ H ≤ e^{qt} erfc`) | not formalized | needs stochastic calculus; the coincidence of the bounded solution with the `L²_ρ` solution is covered by `startup_class_unique` |
| Remark 2 (constant drift) | formalized for `q < b²/4` | `StartupConstant.constant_rate`. The claim for `q > b²/4` (no exponentially stable stationary solution) concerns the continuous spectrum and is not formalized |
| Remark 3 (curved stretching sheet: essential spectrum `[0, ∞)`, numerics) | not formalized | operator spectral theory and numerical computations |
| Prop. 5(1),(2),(3) and their numerical values | formalized | `HermiteAll`, `ShiftedSelected`, `CriticalValue`, `ExactThreshold`, `NuNumeric.prop5_example`, `MuStar.prop5_3_values` |
| Cor. 2 (fixed `C`), `S = 0` | formalized | `ExactSelected` |
| Cor. 2, `S > 0` | open in the paper | numerical evidence only |
| Obs. 4, Lemma 1, Lemma 2 | formalized | `PressureElimination`, `AsymptoticComparison`, `ModeBounds` |
| Prop. 6(a),(b) | formalized | `FarField`, `PressureNonexistence` |
| Remark 4, Prop. 6 for `M > 0` | open in the paper | — |
| Prop. 7 | formalized | `FarField` |
| Numerical tables, figures, benchmark values in the text | out of scope | computations, not theorems |

The one substantive mathematical claim of the paper that is proved there but not formalized here
is existence of the start-up solution for a general drift (Prop. 4(1),(3) on `[0, ∞)`). The
formal theorems for a general drift are proved for every classical solution on `[0, L]`, which
remains a hypothesis. Uniqueness holds for every drift. For `F = ξ` and for a constant drift,
existence is proved.

## Significance
The formalized results cover every stationary (ODE) statement of the paper, including the
structure of the spectrum in Proposition 4. They also cover the parabolic part of Proposition 4:
completely for `F = ξ` (existence, uniqueness, convergence and growth on the half-line), and for a
general drift on truncated domains (uniqueness on the half-line for every drift). What remains is
existence of the start-up solution for a general drift. The formalized results are:
- the slow and fast modes for a general drift, the Kummer basis, and Proposition 3 in full
  (Props. 2(a), 3);
- the stationary content of Proposition 4: the eigenvalues are the resonances `H_f(0) = 0` and
  are simple. Comparison with a ground state gives positivity below `q₁` and a sign change above
  it. For `F = ξ`, the spectrum is exactly `{2kε}`;
- the exact selected solution for every `S` and every `μ ≥ 0`, with Hermite functions of every
  real order and the paper's formula for `Nu_*`. Also positivity, the resonances `q_k = 2kε`, the
  closed form at `S = 0`, and the sign change for `μ > 2` (Prop. 5(1), (2));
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
