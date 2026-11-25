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

### Proposition 5(2) and Corollary 2 at `S = 0`: `ExactSelected.lean` (conditional)
Starting from the closed form `Nu* = √(2A₅PrD) Γ(1-μ/2)/Γ((1-μ)/2)`:
- `Nu* > 0` on `[0, 1)`, `Nu* → 0` as `μ → 1`, and `Nu* < 0` on `(1, 2)`;
- at fixed `C`, `∂Nu*/∂A₆ = Nu*/(2D)`, which has the sign of `1 - μ`, so there is no reversal on
  the positive-flux branch; the elasticity is `A₆/(2D)`;
- `Q_μ(0) > 0` for `μ < 2`.

The closed form itself, derived in the paper with Hermite functions, is **taken as a
definition** here and not derived (see Limitations).

## Faithfulness: deviations from the paper's statements
Every deviation is a **weakening of hypotheses** (a more general theorem) or the explicit
statement of an implicit physical assumption. No conclusion was weakened.

| Item | Paper hypothesis | Formal hypothesis |
|---|---|---|
| Prop. 1 | `F(0) ≥ 0`, `F' ≥ 0`, `F' ≢ 0` | `F` continuous, nondecreasing, non-constant on `[0,∞)`, `F(0) ≥ 0` (implied by the paper's) |
| Prop. 1 | implicit | `A₅Pr > 0`, `A₆ > 0`; classical solution (`H, H'` differentiable on `[0,∞)`) |
| Lemma 1 | `c, h₀ ∈ C¹` | `c, h₀` continuous, `h₀/c` differentiable; `y` differentiable |
| Lemma 2 | `m` continuous | no continuity of `m` needed |
| Prop. 2(c) | `F ∈ C¹` | `F` differentiable; `ε, κ > 0` explicit |
| Prop. 2(b) | `F ∈ C²[0,∞)`, `F∞ > 0` | `F` continuous on `[0,∞)`, `C²` on `(0,∞)`; `F∞ > 0` not needed; "nontrivial" means `H ≢ 0` on `(0,∞)` |
| Prop. 6(b) | `F' → 1`, `F'' → 0` | `F' → 1` only (`F'' → 0` is not needed) |
| Prop. 7 | `B ≥ 0` | not needed (any `B`); `D > 0` and `A₅Pr > 0` made explicit |
| Props. 6–7 | equations on `[0,∞)` | equations required only on `(0,∞)` |

The formal statements use exactly the paper's equations; for example `prop7_curved` uses
`D(H'' + H'/R) + A₃BrM F'² + (A₁A₆/A₂)(AF' + BH) + A₅Pr(κ/R)FH' = 0`.

## Independent verification of the mathematics
While formalizing, every proof in the scope above was re-derived. No errors were found in the
formalized results. The redundant hypotheses noted above (`B ≥ 0` in Prop. 7, `F'' → 0` in
Prop. 6(b)) were identified in the process. The symbolic identities used in Section 4
(dilute coefficients, orientation threshold) agree with `results/data/symbolic_*.txt`.

## Limitations: not formalized
- **Prop. 2(a), Prop. 3 (selected problem), Prop. 5(1), Cor. 2 for `S > 0`.**
  These rest on Kummer and Hermite functions of non-integer order and their large-argument
  asymptotics, which Mathlib does not provide.
- **The non-uniqueness conclusion of Prop. 2** ("the solutions with `H(0) = 1` form a
  one-parameter family on which `Nu` takes every real value") also needs global existence of
  solutions of linear ODEs on `[0,∞)` with prescribed `H(0), H'(0)`. Mathlib's Picard–Lindelöf
  theorem is local, so this is not formalized. What *is* proved is that every solution decays
  (Props. 2(b) and 2(c)).
- **Prop. 4 (start-up selection).** This needs spectral theory of half-line Schrödinger
  operators (discrete, simple spectrum, positivity of the ground state), which Mathlib lacks.
- **Prop. 5(3)** (threshold `μ*`). This needs the series representation and monotonicity of the
  real digamma function; Mathlib has only the complex digamma, without these properties.
- **Obs. 4 (pressure elimination)** is a symbolic identity, already verified by
  `experiments/symbolic/eliminate_pressure.py`. It is not formalized.
- **Numerical results** (tables, benchmark values, `Q_μ > 0` for `S > 0`) are outside the scope
  of a formal proof. The paper itself states that they are numerical evidence.

## Significance
The formalized results are the parts of the paper that make **unconditional** statements about
the models. They are: the bound that makes source-free shape rankings inherit, with compression,
the ranking of the conductivity closure (Prop. 1, Cor. 1); the two far-field inconsistency
theorems of the curved stagnation formulation (Props. 6, 7); and the dilute-order orientation
criterion (Eq. 4.2). These are the results behind checks 1–3 and 5 of the paper's Discussion.
They now hold under precisely stated, and in some cases weaker, hypotheses.
