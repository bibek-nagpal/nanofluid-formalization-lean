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
public import NanofluidFormal

/-!
# Proofs of the statements in `Challenge.lean`

The definitions are copied verbatim from `Challenge.lean`; each theorem is derived from the library
`NanofluidFormal`. The drift hypotheses `IsDrift` are repackaged as `SlowMode.Drift`, and the
weight `e^{ε∫₀^ξ F}` agrees on `[0, ∞)` with `Spectral.rho`.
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

open Nanofluid

lemma IsDrift.drift (hF : IsDrift F F' δ) : SlowMode.Drift F F' δ :=
  ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2⟩

lemma weight_eq {ξ : ℝ} (hξ : 0 ≤ ξ) : weight F ε ξ = Spectral.rho F ε ξ := by
  simp only [weight, Spectral.rho, FastMode.Phi_eq hξ]

lemma isEigen_iff {μ : ℝ} {φ φ' : ℝ → ℝ} :
    IsEigen F ε μ φ φ' ↔ Spectral.IsEigen F ε μ φ φ' := by
  unfold IsEigen Spectral.IsEigen Spectral.InL2
  have h : IntegrableOn (fun ξ => weight F ε ξ * φ ξ ^ 2) (Ioi 0) ↔
      IntegrableOn (fun ξ => Spectral.rho F ε ξ * φ ξ ^ 2) (Ioi 0) :=
    integrableOn_congr_fun (fun ξ hξ => by rw [weight_eq (mem_Ioi.mp hξ).le]) measurableSet_Ioi
  rw [h]
  rfl

theorem fast_mode (hF : IsDrift F F' δ) (hε : 0 < ε) (μ : ℝ) :
    (∃ Hf Hf' : ℝ → ℝ, IsSol F ε μ Hf Hf' ∧ (Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0) ∧
      Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) ∧
    ∀ Hf Hf' : ℝ → ℝ, IsSol F ε μ Hf Hf' → (Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0) →
      (Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) →
      ∀ G G' : ℝ → ℝ, IsSol F ε μ G G' → (G =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) →
        ∃ c, ∀ t ∈ Ici (0:ℝ), G t = c * Hf t ∧ G' t = c * Hf' t :=
  SelectedGeneral.fast_mode hF.drift hε μ

theorem selected_problem (hF : IsDrift F F' δ) (hε : 0 < ε) {μ : ℝ} {Hf Hf' : ℝ → ℝ}
    (hf : IsSol F ε μ Hf Hf') (hfn : Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0)
    (hfo : Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) :
    ((∃ H H' : ℝ → ℝ, IsSol F ε μ H H' ∧ H 0 = 1 ∧ H =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) ↔
      Hf 0 ≠ 0) ∧
    ∀ H H' : ℝ → ℝ, IsSol F ε μ H H' → H 0 = 1 → (H =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) →
      ∀ t ∈ Ici (0:ℝ), H t = Hf t / Hf 0 ∧ H' t = Hf' t / Hf 0 :=
  SelectedGeneral.prop3_selected hF.drift hε hf hfn hfo

theorem eigenvalue_iff (hF : IsDrift F F' δ) (hε : 0 < ε) {μ : ℝ} {Hf Hf' : ℝ → ℝ}
    (hf : IsSol F ε μ Hf Hf') (hfn : Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0)
    (hfo : Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) :
    ((∃ φ φ', IsEigen F ε μ φ φ') ↔ Hf 0 = 0) ∧
    ∀ φ φ', IsEigen F ε μ φ φ' → ∃ c, ∀ t ∈ Ici (0:ℝ), φ t = c * Hf t ∧ φ' t = c * Hf' t := by
  obtain ⟨h1, h2⟩ := Spectral.prop4_eigen hF.drift hε hf hfn hfo
  simp only [isEigen_iff]
  exact ⟨h1, h2⟩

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
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    Spectral.prop4_ground hF.drift hε ⟨hφ, hφ0, hφpos, hφo⟩
  refine ⟨isEigen_iff.mpr h1, fun μ hμ he => h2 μ hμ ?_, h3, h4, fun μ hμ H H' hH hH0 hHo => ?_⟩
  · obtain ⟨ψ, ψ', h⟩ := he
    exact ⟨ψ, ψ', isEigen_iff.mp h⟩
  · rw [← h5 μ hμ H H' hH hH0 hHo]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    simp only [weight_eq (mem_Ioi.mp hξ).le]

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
  obtain ⟨μ₁, h0, ⟨φ, φ', he, hpos⟩, hmin, hfin, -, hunb, hsimple, hzeros⟩ :=
    Spectrum.prop4_spectrum hF.drift hε
  refine ⟨μ₁, h0, ⟨φ, φ', isEigen_iff.mpr he, hpos⟩, fun μ ⟨ψ, ψ', h⟩ => hmin μ
    ⟨ψ, ψ', isEigen_iff.mp h⟩, fun M => ?_, fun M => ?_,
    fun μ φ φ' ψ ψ' h1 h2 => hsimple μ φ φ' ψ ψ' (isEigen_iff.mp h1) (isEigen_iff.mp h2),
    fun μ μ' φ φ' ψ ψ' h h1 h2 => hzeros μ μ' φ φ' ψ ψ' h (isEigen_iff.mp h1) (isEigen_iff.mp h2)⟩
  · simpa only [isEigen_iff] using hfin M
  · obtain ⟨μ, hμ, ψ, ψ', h⟩ := hunb M
    exact ⟨μ, hμ, ψ, ψ', isEigen_iff.mpr h⟩

theorem exact_selected {c D μ : ℝ} (hc : 0 < c) (hD : 0 < D) (hμ : 0 ≤ μ) :
    ((∃ H H' : ℝ → ℝ, IsSol (fun ξ => ξ) (c / D) μ H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => ξ ^ (-μ))) ↔ ∀ k : ℕ, μ ≠ 2 * (k + 1)) ∧
    ((∀ k : ℕ, μ ≠ 2 * (k + 1)) →
      ∃ H H' : ℝ → ℝ, IsSol (fun ξ => ξ) (c / D) μ H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => ξ ^ (-μ)) ∧ -D * H' 0 = NuStar c D μ ∧
      ∀ G G' : ℝ → ℝ, IsSol (fun ξ => ξ) (c / D) μ G G' → G 0 = 1 →
        (G =o[atTop] fun ξ => ξ ^ (-μ)) → ∀ t ∈ Ici (0:ℝ), G t = H t ∧ G' t = H' t) := by
  have h := HermiteAll.prop5_S0_all hc hD hμ
  simp only [add_zero] at h
  exact h

theorem eigenvalues_linear (hε : 0 < ε) {μ : ℝ} (hμ : 0 ≤ μ) :
    ((∃ φ φ', IsEigen (fun ξ => ξ) ε μ φ φ') ↔ ∃ k : ℕ, μ = 2 * (k + 1)) ∧
    (2 < μ → ∀ H H' : ℝ → ℝ, IsSol (fun ξ => ξ) ε μ H H' → H 0 = 1 →
      (H =o[atTop] fun ξ => ξ ^ (-μ)) → ∃ ξ, 0 < ξ ∧ H ξ < 0) := by
  obtain ⟨h1, -, h3⟩ := Spectral.prop4_S0 hε hμ
  simp only [add_zero] at h1 h3
  simp only [isEigen_iff]
  exact ⟨h1, h3⟩

end NanofluidChallenge
