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
- `exists_linear_second_order`: `H'' + pH' + qH = 0` with `p, q` continuous on `[a, ∞)` has a
  solution for any `H(a)`, `H'(a)`.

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

The results in `ExactSelected.lean` are stated for the closed form. On `0 ≤ μ < 1` that formula
is now *derived* as the Nusselt number of an explicit selected solution. On `1 ≤ μ < 2` it is
still taken from the paper.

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
- Not proved here: uniqueness of `H_L` on `[0, L]`, Prop. 3(3) (prescribed far-field amplitude),
  and the general drift `F = ξ + δ + r`.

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
| Prop. 2(a), mode asymptotics `H_s ~ x^{-μ}`, `H_f ~ x^{μ-1}e^{-εx²/2}`, Kummer basis | not formalized | needs Kummer `U` asymptotics, or a Levinson-type construction of the two modes |
| Prop. 3 for general `F = ξ + δ + r`; Prop. 3(3); uniqueness of `H_L` | not formalized | rests on the mode asymptotics of Prop. 2(a) (done here only for `F = ξ`, `S = 0`, `μ < 1`) |
| Prop. 4 (start-up selection) | not formalized | needs spectral theory of half-line Schrödinger operators and parabolic evolution, absent from Mathlib |
| Prop. 5(1) for `S > 0` or `μ ≥ 1` | not formalized | Hermite functions beyond the integral representation |
| Prop. 5(3), numerical values `μ* = 0.3967, 0.3198, 0.2546` | not formalized | rigorous numerical evaluation of `ψ` |
| Cor. 2 for `S > 0` (`Q_μ > 0`) | **open** | the paper offers numerical evidence only; no proof exists |
| Prop. 6, existence for `M > 0` | **open** | stated as open in the paper |
| Numerical tables and benchmarks | out of scope | computations, not theorems |

## Significance
The formalized results cover every unconditional theorem of the paper except those resting on
the mode asymptotics for general drift and on spectral theory (Props. 2(a) modes, 3 for general `F`, 4):
- the source-free sensitivity bound and its finite-difference form (Prop. 1, Cor. 1);
- the dilute-order orientation criterion and the closure observations (Section 4);
- decay of every solution and the resulting non-uniqueness of the source problem (Prop. 2,
  all cases);
- the selected problem for `F = ξ`: existence, uniqueness, convergence of truncations, the explicit
  solution and its conductivity-reversal threshold (Props. 3(1)-(2), 5 for `S = 0`,
  Cor. 2 at `S = 0`);
- pressure elimination and the far-field inconsistency theorems (Obs. 4, Props. 6, 7).

Two pieces of general mathematics were developed along the way and are candidates for Mathlib:
global existence for Lipschitz and linear ODEs (`GlobalODE.lean`) and basic theory of the real
digamma function (`Digamma.lean`). The asymptotic tools (`AsymptoticComparison.lean`,
`ModeBounds.lean`, `FlatDecay.lean`) are also stated independently of the physical problem.
