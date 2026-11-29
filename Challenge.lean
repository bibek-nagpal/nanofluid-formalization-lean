/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Selection, resonance and start-up for the energy equation `H'' + εF H' + εμ H = 0`

Statements (with `sorry`) of headline results of *Reliability of particle-shape rankings in
nanofluid boundary-layer models*, for comparison by Palomar's Comparator. They are proved in
`Solution.lean` from the library `NanofluidFormal`. Only Mathlib is imported here.

Setting (the paper's Section 3, flat stagnation flow). The temperature profile `H` on `[0, ∞)`
solves `H'' + ε F H' + q H = 0` with `q = εμ`, `ε > 0`. The flow enters through a prescribed drift
`F`, asymptotically `F = ξ + δ + r(ξ)`. The *slow mode* behaves like `(ξ+δ)^{-μ}`. The *fast mode*
is the solution with `H = o((ξ+δ)^{-μ})`. Under `IsDrift` it behaves like
`C (ξ+δ)^{μ-1} e^{-εΦ(ξ)}`, `Φ = ∫₀^ξ F`, with `C ≠ 0`. It takes the Gaussian form
`(ξ+δ)^{μ-1} e^{-ε(ξ+δ)²/2}` only under the additional condition `r ∈ L¹(0, ∞)`, which holds under
the paper's hypothesis `|r| ≤ K e^{-cξ}`. The asymptotic form is not part of the compared
statements. The *selected problem* is `H(0) = 1`, `H = o((ξ+δ)^{-μ})`.

Hypotheses on the drift (`IsDrift`):
- `F` is continuous on `[0, ∞)`;
- `F' → 1`;
- `F - ξ - δ = O(ξ⁻¹)`.

These are implied by the paper's hypothesis `|r| + |r'| ≤ K e^{-cξ}` (Proposition 2(a)).
-/

@[expose] public section

open Filter Topology Set Asymptotics Real MeasureTheory

namespace NanofluidChallenge

/-- `(H, H')` solves `H'' + ε F H' + ε μ H = 0` on `[0, ∞)`: `H' = dH/dξ` and
`(H')' = -ε F H' - ε μ H`, with one-sided derivatives at `ξ = 0`. -/
def IsSol (F : ℝ → ℝ) (ε μ : ℝ) (H H' : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt H (H' t) (Ici 0) t ∧
    HasDerivWithinAt H' (-(ε * F t * H' t) - ε * μ * H t) (Ici 0) t

/-- Hypotheses on the drift `F` with derivative `F'` and shift `δ`. -/
def IsDrift (F F' : ℝ → ℝ) (δ : ℝ) : Prop :=
  ContinuousOn F (Ici 0) ∧ (∀ x ∈ Ioi (0:ℝ), HasDerivAt F (F' x) x) ∧
    Tendsto F' atTop (𝓝 1) ∧ (fun ξ => F ξ - ξ - δ) =O[atTop] fun ξ => ξ⁻¹

/-- The weight `ρ = e^{εΦ}`, `Φ(ξ) = ∫₀^ξ F`, of the space `L²_ρ` of Proposition 4. -/
noncomputable def weight (F : ℝ → ℝ) (ε ξ : ℝ) : ℝ := exp (ε * ∫ t in (0:ℝ)..ξ, F t)

/-- `q = εμ` is a Dirichlet eigenvalue with eigenfunction `φ`: `φ` solves the stationary equation,
`φ(0) = 0`, `φ'(0) ≠ 0` (nontrivial), and `∫₀^∞ ρ φ² < ∞`. -/
def IsEigen (F : ℝ → ℝ) (ε μ : ℝ) (φ φ' : ℝ → ℝ) : Prop :=
  IsSol F ε μ φ φ' ∧ φ 0 = 0 ∧ φ' 0 ≠ 0 ∧
    IntegrableOn (fun ξ => weight F ε ξ * φ ξ ^ 2) (Ioi 0)

/-- The closed-form Nusselt number of the selected solution for `F = ξ`:
`Nu_* = √(2cD) Γ(1 - μ/2)/Γ((1 - μ)/2)` (with `ε = c/D`). -/
noncomputable def NuStar (c D μ : ℝ) : ℝ :=
  √(2 * c * D) * Gamma (1 - μ / 2) / Gamma ((1 - μ) / 2)

variable {F F' : ℝ → ℝ} {δ ε : ℝ}

/-- **Proposition 2(a), fast mode.** There is a nontrivial solution with zero slow amplitude,
`H_f = o((ξ+δ)^{-μ})`, and it is unique up to a constant factor. -/
theorem fast_mode (hF : IsDrift F F' δ) (hε : 0 < ε) (μ : ℝ) :
    (∃ Hf Hf' : ℝ → ℝ, IsSol F ε μ Hf Hf' ∧ (Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0) ∧
      Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) ∧
    ∀ Hf Hf' : ℝ → ℝ, IsSol F ε μ Hf Hf' → (Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0) →
      (Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) →
      ∀ G G' : ℝ → ℝ, IsSol F ε μ G G' → (G =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) →
        ∃ c, ∀ t ∈ Ici (0:ℝ), G t = c * Hf t ∧ G' t = c * Hf' t := by
  sorry

/-- **Proposition 3(1), selected problem.** Let `H_f` be a nontrivial fast solution. The selected
problem (`H(0) = 1`, `H = o((ξ+δ)^{-μ})`) has a solution if and only if `H_f(0) ≠ 0`; it is then
unique, `H_sel = H_f/H_f(0)`. -/
theorem selected_problem (hF : IsDrift F F' δ) (hε : 0 < ε) {μ : ℝ} {Hf Hf' : ℝ → ℝ}
    (hf : IsSol F ε μ Hf Hf') (hfn : Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0)
    (hfo : Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) :
    ((∃ H H' : ℝ → ℝ, IsSol F ε μ H H' ∧ H 0 = 1 ∧ H =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) ↔
      Hf 0 ≠ 0) ∧
    ∀ H H' : ℝ → ℝ, IsSol F ε μ H H' → H 0 = 1 → (H =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) →
      ∀ t ∈ Ici (0:ℝ), H t = Hf t / Hf 0 ∧ H' t = Hf' t / Hf 0 := by
  sorry

/-- **Proposition 4, eigenvalues.** `q = εμ` is a Dirichlet eigenvalue (in `L²_ρ`) if and only if
the fast solution vanishes at the wall; every eigenfunction is a multiple of `H_f` (simple
eigenvalue). -/
theorem eigenvalue_iff (hF : IsDrift F F' δ) (hε : 0 < ε) {μ : ℝ} {Hf Hf' : ℝ → ℝ}
    (hf : IsSol F ε μ Hf Hf') (hfn : Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0)
    (hfo : Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) :
    ((∃ φ φ', IsEigen F ε μ φ φ') ↔ Hf 0 = 0) ∧
    ∀ φ φ', IsEigen F ε μ φ φ' → ∃ c, ∀ t ∈ Ici (0:ℝ), φ t = c * Hf t ∧ φ' t = c * Hf' t := by
  sorry

/-- **Proposition 4(2),(3), comparison with a positive ground state.** Suppose `φ₁` solves the
equation with `μ₁`, `φ₁(0) = 0`, `φ₁ > 0` on `(0, ∞)`, and `φ₁ = o((ξ+δ)^{-μ₁})`. Then `φ₁` is an
eigenfunction and `q₁ = εμ₁` is the lowest eigenvalue. For `μ < μ₁` the selected problem has a
solution, positive on `[0, ∞)`. For `μ > μ₁` every selected solution takes negative values. For
`μ ≠ μ₁`, `∫₀^∞ ρ φ₁ H_sel = φ₁'(0)/(ε(μ₁ - μ))`. -/
theorem ground_state_comparison (hF : IsDrift F F' δ) (hε : 0 < ε) {μ₁ : ℝ} {φ φ' : ℝ → ℝ}
    (hφ : IsSol F ε μ₁ φ φ') (hφ0 : φ 0 = 0) (hφpos : ∀ ξ, 0 < ξ → 0 < φ ξ)
    (hφo : φ =o[atTop] fun ξ => (ξ + δ) ^ (-μ₁)) :
    IsEigen F ε μ₁ φ φ' ∧
    (∀ μ, μ < μ₁ → ¬ ∃ ψ ψ', IsEigen F ε μ ψ ψ') ∧
    (∀ μ, μ < μ₁ → ∃ H H' : ℝ → ℝ, IsSol F ε μ H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) ∧ ∀ ξ ∈ Ici (0:ℝ), 0 < H ξ) ∧
    (∀ μ, μ₁ < μ → ∀ H H' : ℝ → ℝ, IsSol F ε μ H H' → H 0 = 1 →
      (H =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) → ∃ ξ, 0 < ξ ∧ H ξ < 0) ∧
    (∀ μ, μ ≠ μ₁ → ∀ H H' : ℝ → ℝ, IsSol F ε μ H H' → H 0 = 1 →
      (H =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) →
      ∫ ξ in Ioi 0, weight F ε ξ * φ ξ * H ξ = φ' 0 / (ε * (μ₁ - μ))) := by
  sorry

/-- The zeros of `y` in `(0, ∞)`. -/
def zeros (y : ℝ → ℝ) : Set ℝ := {t | 0 < t ∧ y t = 0}

/-- **Proposition 4, the spectrum, for a general drift.** The Dirichlet eigenvalues `q = εμ` in
`L²_ρ` form an unbounded increasing sequence without finite accumulation points: there is a least
eigenvalue `μ₁ > 0` with a positive eigenfunction, only finitely many eigenvalues lie below any
bound, eigenvalues exist above any bound, every eigenvalue is simple, and the number of zeros in
`(0, ∞)` of the eigenfunctions increases strictly with the eigenvalue. (The paper derives this
from a compact embedding for the operator `T`; here it is stated directly for the ODE.) -/
theorem spectrum (hF : IsDrift F F' δ) (hε : 0 < ε) :
    ∃ μ₁, 0 < μ₁ ∧ (∃ φ φ', IsEigen F ε μ₁ φ φ' ∧ ∀ ξ, 0 < ξ → 0 < φ ξ) ∧
      (∀ μ, (∃ φ φ', IsEigen F ε μ φ φ') → μ₁ ≤ μ) ∧
      (∀ M, {μ | μ ≤ M ∧ ∃ φ φ', IsEigen F ε μ φ φ'}.Finite) ∧
      (∀ M, ∃ μ, M ≤ μ ∧ ∃ φ φ', IsEigen F ε μ φ φ') ∧
      (∀ μ φ φ' ψ ψ', IsEigen F ε μ φ φ' → IsEigen F ε μ ψ ψ' →
        ∃ c, ∀ t ∈ Ici (0:ℝ), ψ t = c * φ t) ∧
      (∀ μ μ' φ φ' ψ ψ', μ < μ' → IsEigen F ε μ φ φ' → IsEigen F ε μ' ψ ψ' →
        (zeros φ).ncard < (zeros ψ).ncard) := by
  sorry

/-- **Proposition 5(1),(2) for `F = ξ` (`S = 0`), every `μ ≥ 0`.** With `ε = c/D`:
- the selected problem is solvable if and only if `μ ∉ {2, 4, 6, …}`;
- off these resonances the selected solution is unique, and its Nusselt number `-D H'(0)` is the
  closed form `NuStar c D μ`. -/
theorem exact_selected {c D μ : ℝ} (hc : 0 < c) (hD : 0 < D) (hμ : 0 ≤ μ) :
    ((∃ H H' : ℝ → ℝ, IsSol (fun ξ => ξ) (c / D) μ H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => ξ ^ (-μ))) ↔ ∀ k : ℕ, μ ≠ 2 * (k + 1)) ∧
    ((∀ k : ℕ, μ ≠ 2 * (k + 1)) →
      ∃ H H' : ℝ → ℝ, IsSol (fun ξ => ξ) (c / D) μ H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => ξ ^ (-μ)) ∧ -D * H' 0 = NuStar c D μ ∧
      ∀ G G' : ℝ → ℝ, IsSol (fun ξ => ξ) (c / D) μ G G' → G 0 = 1 →
        (G =o[atTop] fun ξ => ξ ^ (-μ)) → ∀ t ∈ Ici (0:ℝ), G t = H t ∧ G' t = H' t) := by
  sorry

/-- **Propositions 4 and 5(2) for `F = ξ`.** The Dirichlet eigenvalues are exactly `q_k = 2kε`,
`k = 1, 2, …` (`μ ∈ {2, 4, …}`), and for every `μ > 2` every selected solution changes sign. -/
theorem eigenvalues_linear (hε : 0 < ε) {μ : ℝ} (hμ : 0 ≤ μ) :
    ((∃ φ φ', IsEigen (fun ξ => ξ) ε μ φ φ') ↔ ∃ k : ℕ, μ = 2 * (k + 1)) ∧
    (2 < μ → ∀ H H' : ℝ → ℝ, IsSol (fun ξ => ξ) ε μ H H' → H 0 = 1 →
      (H =o[atTop] fun ξ => ξ ^ (-μ)) → ∃ ξ, 0 < ξ ∧ H ξ < 0) := by
  sorry

end NanofluidChallenge
