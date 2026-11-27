/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import NanofluidFormal.HeatKernel
public import NanofluidFormal.StartupSpectral

/-!
# The cold start-up problem for `F = ξ` on the half-line: existence, convergence, growth

For `F = ξ` the start-up operator `∂_ξ² + εξ∂_ξ` becomes the heat operator in the variables
`x = ξ e^{εt}`, `τ = (e^{2εt} - 1)/(2ε)`: if `v_τ = v_xx`, then `u(t, ξ) = v(τ(t), ξ e^{εt})` solves
`u_t = u_ξξ + εξ u_ξ`. With the Dirichlet heat kernel of the half-line (`Heat.heatDir`) this gives
an explicit classical solution of the paper's start-up problem (4.4) on `(0, ∞) × [0, ∞)`:
`H(t, ξ) = H_sel(ξ) + e^{qt} v(τ(t), ξ e^{εt})`, `v(0, ·) = -H_sel`.

* `hasDerivAt_U_x`, `hasDerivAt_U_xx`, `hasDerivAt_U_t`: `U = v(τ(t), ξ e^{εt})` is a classical
  solution of `U_t = U_ξξ + εξ U_ξ` for `t > 0`, with `U(t, 0) = 0`.
* `startup_exists` (**existence for (4.4)**): `H` is a classical solution with `H(t, 0) = 1`,
  `H(t, ξ) → 0` as `t → 0⁺` for every `ξ > 0`, and `∫₀ᴸ ρ H(t)² → 0` (cold start in `L²_ρ`).
* `startup_rate` (**Prop. 4(1), Prop. 5(2)**): `|H(t, ξ) - H_sel(ξ)| ≤ C ξ e^{-(q₁ - q)t}` for
  `t ≥ ln 2/(2ε)`, `ξ ≥ 0`, with `q₁ = 2ε`.
* `startup_asymp` (**Prop. 4(3)**): `e^{(q₁ - q)t}(H(t, ξ) - H_sel(ξ)) → κ ξ e^{-εξ²/2}` with
  `κ ≠ 0`, the ground state `φ₁ = ξ e^{-εξ²/2}`. So for `q < q₁` the rate is sharp, and for `q > q₁`
  the deviation grows like `e^{(q - q₁)t}` at every `ξ > 0`.
-/

@[expose] public section

open Filter Topology Set Real MeasureTheory Asymptotics
open scoped Interval

namespace Nanofluid.Explicit

open Nanofluid.Heat Nanofluid.SelectedGeneral Nanofluid.Spectral

variable {ε : ℝ}

/-! ### Ornstein–Uhlenbeck variables -/

/-- The heat time `τ(t) = (e^{2εt} - 1)/(2ε)`. -/
noncomputable def tau (ε t : ℝ) : ℝ := (exp (2 * ε * t) - 1) / (2 * ε)

lemma tau_pos (hε : 0 < ε) {t : ℝ} (ht : 0 < t) : 0 < tau ε t := by
  have : 1 < exp (2 * ε * t) := by
    have := add_one_lt_exp (by positivity : 2 * ε * t ≠ 0); linarith [mul_pos (mul_pos two_pos hε) ht]
  unfold tau; exact div_pos (by linarith) (by positivity)

lemma tau_mono (hε : 0 < ε) {s t : ℝ} (h : s ≤ t) : tau ε s ≤ tau ε t := by
  unfold tau
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : exp (2 * ε * s) ≤ exp (2 * ε * t) := exp_le_exp.mpr (by nlinarith)
  linarith

lemma hasDerivAt_tau (hε : 0 < ε) (t : ℝ) : HasDerivAt (tau ε) (exp (ε * t) ^ 2) t := by
  have h := ((((hasDerivAt_id t).const_mul (2 * ε)).exp).sub_const 1).div_const (2 * ε)
  have hε' : (2 * ε) ≠ 0 := by positivity
  have e : exp (ε * t) ^ 2 = exp (2 * ε * t) := by rw [← exp_nat_mul]; ring_nf
  refine h.congr_deriv ?_
  rw [e]
  simp only [id]
  field_simp

lemma hasDerivAt_X (ξ ε s : ℝ) :
    HasDerivAt (fun r => ξ * exp (ε * r)) (ξ * (exp (ε * s) * ε)) s := by
  have h := (((hasDerivAt_id s).const_mul ε).exp).const_mul ξ
  exact h.congr_deriv (by simp)

/-! ### The transformed Dirichlet solution -/

/-- `U(t, ξ) = v(τ(t), ξ e^{εt})`, with `v` the Dirichlet heat solution with initial value `g`. -/
noncomputable def U (ε : ℝ) (g : ℝ → ℝ) (t ξ : ℝ) : ℝ := heatDir g (tau ε t) (ξ * exp (ε * t))

/-- `∂_ξ U`. -/
noncomputable def Ux (ε : ℝ) (g : ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  exp (ε * t) * ∫ y in Ioi 0, Dx (tau ε t) (ξ * exp (ε * t)) y * g y

/-- `∂_ξ² U`. -/
noncomputable def Uxx (ε : ℝ) (g : ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  exp (ε * t) ^ 2 * ∫ y in Ioi 0, Dxx (tau ε t) (ξ * exp (ε * t)) y * g y

lemma U_zero (g : ℝ → ℝ) (t : ℝ) : U ε g t 0 = 0 := by
  simp [U, heatDir_zero]

section Derivatives

variable {g : ℝ → ℝ} {M : ℝ}

lemma abs_mul_exp_le {ξ₀ ξ e : ℝ} (he : 0 < e) (hξ : ξ ∈ Ioo (ξ₀ - 1) (ξ₀ + 1)) :
    |ξ * e| ≤ (|ξ₀| + 1) * e := by
  rw [abs_mul, abs_of_pos he]
  refine mul_le_mul_of_nonneg_right ?_ he.le
  rw [abs_le]
  constructor <;> linarith [neg_abs_le ξ₀, le_abs_self ξ₀, hξ.1, hξ.2]

/-- `U` is differentiable in `ξ` with derivative `U_ξ`. -/
theorem hasDerivAt_U_x (hε : 0 < ε) (hg : Continuous g) (hM : ∀ y, 0 ≤ y → |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (ξ₀ : ℝ) : HasDerivAt (U ε g t) (Ux ε g t ξ₀) ξ₀ := by
  set τ := tau ε t with hτdef
  set e := exp (ε * t) with hedef
  have hτ : 0 < τ := tau_pos hε ht
  have he : 0 < e := exp_pos _
  set R := (|ξ₀| + 1) * e with hR
  have hs : Ioo (ξ₀ - 1) (ξ₀ + 1) ∈ 𝓝 ξ₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hmem : ξ₀ ∈ Ioo (ξ₀ - 1) (ξ₀ + 1) := ⟨by linarith, by linarith⟩
  have hB : Integrable fun y => (1 + e) * Bnd τ τ R y := (integrable_Bnd hτ).const_mul _
  have hBn := fun y => Bnd_nonneg (a := τ) (b := τ) (R := R) hτ y
  have h := hasDerivAt_integral_Ioi (k := fun ξ y => D τ (ξ * e) y)
    (k' := fun ξ y => e * Dx τ (ξ * e) y) (B := fun y => (1 + e) * Bnd τ τ R y) (g := g)
    hs hB (fun ξ => continuous_D _ _) (continuous_const.mul (continuous_Dx _ _))
    (fun y => ((D_bound hτ le_rfl le_rfl (abs_mul_exp_le he hmem) y).1).trans
      (le_mul_of_one_le_left (hBn y) (by linarith)))
    (fun ξ hξ y => by
      rw [abs_mul, abs_of_pos he]
      exact (mul_le_mul_of_nonneg_left (D_bound hτ le_rfl le_rfl (abs_mul_exp_le he hξ) y).2.1
        he.le).trans (mul_le_mul_of_nonneg_right (by linarith) (hBn y)))
    (fun ξ _ y => (hasDerivAt_D_x hτ (hasDerivAt_mul_const e) y).congr_deriv (by ring)) hg hM
  refine h.congr_deriv ?_
  simp only [Ux, ← hτdef, ← hedef, ← integral_const_mul]
  congr 1; funext y; ring

/-- `U_ξ` is differentiable in `ξ` with derivative `U_ξξ`. -/
theorem hasDerivAt_U_xx (hε : 0 < ε) (hg : Continuous g) (hM : ∀ y, 0 ≤ y → |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (ξ₀ : ℝ) : HasDerivAt (Ux ε g t) (Uxx ε g t ξ₀) ξ₀ := by
  set τ := tau ε t with hτdef
  set e := exp (ε * t) with hedef
  have hτ : 0 < τ := tau_pos hε ht
  have he : 0 < e := exp_pos _
  set R := (|ξ₀| + 1) * e with hR
  have hs : Ioo (ξ₀ - 1) (ξ₀ + 1) ∈ 𝓝 ξ₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hmem : ξ₀ ∈ Ioo (ξ₀ - 1) (ξ₀ + 1) := ⟨by linarith, by linarith⟩
  have hB : Integrable fun y => (1 + e) * Bnd τ τ R y := (integrable_Bnd hτ).const_mul _
  have hBn := fun y => Bnd_nonneg (a := τ) (b := τ) (R := R) hτ y
  have h := hasDerivAt_integral_Ioi (k := fun ξ y => Dx τ (ξ * e) y)
    (k' := fun ξ y => e * Dxx τ (ξ * e) y) (B := fun y => (1 + e) * Bnd τ τ R y) (g := g)
    hs hB (fun ξ => continuous_Dx _ _) (continuous_const.mul (continuous_Dxx _ _))
    (fun y => ((D_bound hτ le_rfl le_rfl (abs_mul_exp_le he hmem) y).2.1).trans
      (le_mul_of_one_le_left (hBn y) (by linarith)))
    (fun ξ hξ y => by
      rw [abs_mul, abs_of_pos he]
      exact (mul_le_mul_of_nonneg_left (D_bound hτ le_rfl le_rfl (abs_mul_exp_le he hξ) y).2.2
        he.le).trans (mul_le_mul_of_nonneg_right (by linarith) (hBn y)))
    (fun ξ _ y => (hasDerivAt_Dx_x hτ (hasDerivAt_mul_const e) y).congr_deriv (by ring)) hg hM
  have h2 := h.const_mul e
  refine h2.congr_deriv ?_
  simp only [Uxx, ← hτdef, ← hedef, ← integral_const_mul, sq, mul_assoc]

/-- `U` is differentiable in `t` with `U_t = U_ξξ + εξ U_ξ`. -/
theorem hasDerivAt_U_t (hε : 0 < ε) (hg : Continuous g) (hM : ∀ y, 0 ≤ y → |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    HasDerivAt (fun s => U ε g s ξ) (Uxx ε g t ξ + ε * ξ * Ux ε g t ξ) t := by
  set a := tau ε (t / 2) with ha
  set b := tau ε (2 * t) with hb
  have ha0 : 0 < a := tau_pos hε (by linarith)
  set R := |ξ| * exp (ε * (2 * t)) with hR
  set c₁ := exp (ε * (2 * t)) ^ 2 with hc₁
  set c₂ := |ξ| * (exp (ε * (2 * t)) * ε) with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hs : Ioo (t / 2) (2 * t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hmem : t ∈ Ioo (t / 2) (2 * t) := ⟨by linarith, by linarith⟩
  have hτab : ∀ s ∈ Ioo (t / 2) (2 * t), a ≤ tau ε s ∧ tau ε s ≤ b := fun s hs =>
    ⟨tau_mono hε hs.1.le, tau_mono hε hs.2.le⟩
  have hexp : ∀ s ∈ Ioo (t / 2) (2 * t), exp (ε * s) ≤ exp (ε * (2 * t)) := fun s hs =>
    exp_le_exp.mpr (by nlinarith [hs.2])
  have hXR : ∀ s ∈ Ioo (t / 2) (2 * t), |ξ * exp (ε * s)| ≤ R := fun s hs => by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hexp s hs) (abs_nonneg _)
  have hB : Integrable fun y => (1 + c₁ + c₂) * Bnd a b R y := (integrable_Bnd
    (ha0.trans_le ((hτab t hmem).1.trans (hτab t hmem).2))).const_mul _
  have hBn := fun y => Bnd_nonneg (a := a) (b := b) (R := R) ha0 y
  have h := hasDerivAt_integral_Ioi (k := fun s y => D (tau ε s) (ξ * exp (ε * s)) y)
    (k' := fun s y => Dxx (tau ε s) (ξ * exp (ε * s)) y * exp (ε * s) ^ 2 +
      Dx (tau ε s) (ξ * exp (ε * s)) y * (ξ * (exp (ε * s) * ε)))
    (B := fun y => (1 + c₁ + c₂) * Bnd a b R y) (g := g) hs hB (fun s => continuous_D _ _)
    (((continuous_Dxx _ _).mul continuous_const).add ((continuous_Dx _ _).mul continuous_const))
    (fun y => ((D_bound ha0 (hτab t hmem).1 (hτab t hmem).2 (hXR t hmem) y).1).trans
      (le_mul_of_one_le_left (hBn y) (by linarith)))
    (fun s hs' y => by
      obtain ⟨-, h2, h3⟩ := D_bound ha0 (hτab s hs').1 (hτab s hs').2 (hXR s hs') y
      have hq1 : exp (ε * s) ^ 2 ≤ c₁ := pow_le_pow_left₀ (exp_pos _).le (hexp s hs') 2
      have hq2 : |ξ * (exp (ε * s) * ε)| ≤ c₂ := by
        rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hexp s hs') hε.le)
          (abs_nonneg _)
      calc |Dxx (tau ε s) (ξ * exp (ε * s)) y * exp (ε * s) ^ 2 +
            Dx (tau ε s) (ξ * exp (ε * s)) y * (ξ * (exp (ε * s) * ε))|
          ≤ Bnd a b R y * c₁ + Bnd a b R y * c₂ := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ exp (ε * s) ^ 2)]
              exact mul_le_mul h3 hq1 (by positivity) (hBn y)
            · rw [abs_mul]
              exact mul_le_mul h2 hq2 (abs_nonneg _) (hBn y)
        _ ≤ (1 + c₁ + c₂) * Bnd a b R y := by nlinarith [hBn y])
    (fun s hs' y => hasDerivAt_D_comp (hasDerivAt_tau hε s) (hasDerivAt_X ξ ε s)
      (tau_pos hε (by linarith [hs'.1])) y) hg hM
  refine h.congr_deriv ?_
  have hτ := tau_pos hε ht
  have hXR' := hXR t hmem
  have hi1 : IntegrableOn (fun y => Dxx (tau ε t) (ξ * exp (ε * t)) y * g y) (Ioi 0) :=
    integrableOn_kernel_mul (continuous_Dxx _ _) (integrable_Bnd (ha0.trans_le
      ((hτab t hmem).1.trans (hτab t hmem).2)))
      (fun y => (D_bound ha0 (hτab t hmem).1 (hτab t hmem).2 hXR' y).2.2) hg hM
  have hi2 : IntegrableOn (fun y => Dx (tau ε t) (ξ * exp (ε * t)) y * g y) (Ioi 0) :=
    integrableOn_kernel_mul (continuous_Dx _ _) (integrable_Bnd (ha0.trans_le
      ((hτab t hmem).1.trans (hτab t hmem).2)))
      (fun y => (D_bound ha0 (hτab t hmem).1 (hτab t hmem).2 hXR' y).2.1) hg hM
  have e : ∫ y in Ioi 0, (Dxx (tau ε t) (ξ * exp (ε * t)) y * exp (ε * t) ^ 2 +
      Dx (tau ε t) (ξ * exp (ε * t)) y * (ξ * (exp (ε * t) * ε))) * g y =
      ∫ y in Ioi 0, (exp (ε * t) ^ 2 * (Dxx (tau ε t) (ξ * exp (ε * t)) y * g y) +
        ξ * (exp (ε * t) * ε) * (Dx (tau ε t) (ξ * exp (ε * t)) y * g y)) :=
    integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [e, integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
    integral_const_mul, Uxx, Ux]
  ring

end Derivatives

/-! ### The selected solution for `F = ξ` -/

section Selected

variable {μ : ℝ} {Hs Hs' : ℝ → ℝ}

/-- The initial value `-H_sel` of the deviation, extended to `ℝ` by `H_sel(0)` on `(-∞, 0)`. -/
noncomputable def gsel (Hs : ℝ → ℝ) (y : ℝ) : ℝ := -Hs (max y 0)

lemma continuous_gsel (hHs : IsSol (fun ξ => ξ + 0) ε μ Hs Hs') : Continuous (gsel Hs) :=
  (hHs.continuousOn.1.comp_continuous (continuous_id.max continuous_const)
    fun y => mem_Ici.mpr (le_max_right y 0)).neg

lemma gsel_bounded (hHs : IsSol (fun ξ => ξ + 0) ε μ Hs Hs') (hμ : 0 ≤ μ)
    (hso : Hs =o[atTop] fun ξ => (ξ + 0) ^ (-μ)) : ∃ M, ∀ y, 0 ≤ y → |gsel Hs y| ≤ M := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp ((hso.bound one_pos).and (eventually_ge_atTop 1))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hHs.continuousOn.1.mono (Icc_subset_Ici_self : Icc 0 (max X 0) ⊆ Ici 0))
  refine ⟨max C 1, fun y hy => ?_⟩
  rw [gsel, abs_neg, max_eq_left hy]
  by_cases hyX : y ≤ max X 0
  · have := hC y ⟨hy, hyX⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · push Not at hyX
    obtain ⟨h1, h2⟩ := hX y (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hyX))
    have h3 : ‖(y + 0) ^ (-μ)‖ ≤ 1 := by
      rw [add_zero, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos (by linarith) _)]
      exact rpow_le_one_of_one_le_of_nonpos h2 (by linarith)
    rw [Real.norm_eq_abs] at h1
    exact (h1.trans (by linarith)).trans (le_max_right _ _)

lemma rho_phi1 {ξ : ℝ} (hξ : 0 ≤ ξ) :
    rho (fun ξ => ξ + 0) ε ξ * (ξ * exp (-(ε / 2 * ξ ^ 2))) = ξ := by
  have hP : Nanofluid.FastMode.Phi (fun ξ => ξ + 0) ξ = ξ ^ 2 / 2 := by
    rw [Nanofluid.FastMode.Phi_eq hξ]; simp [integral_id]
  rw [rho, hP, mul_left_comm, ← exp_add,
    show ε * (ξ ^ 2 / 2) + -(ε / 2 * ξ ^ 2) = 0 by ring, exp_zero, mul_one]

/-- `y ↦ y H_sel(y)` is integrable, and `∫₀^∞ y H_sel(y) dy = 1/(ε(2 - μ))`: this is
`⟨H_sel, φ₁⟩_ρ = φ₁'(0)/(q₁ - q)` with `ρφ₁ = ξ`. -/
lemma moment_gsel (hε : 0 < ε) (hHs : IsSol (fun ξ => ξ + 0) ε μ Hs Hs') (hs0 : Hs 0 = 1)
    (hso : Hs =o[atTop] fun ξ => (ξ + 0) ^ (-μ)) :
    IntegrableOn (fun y => y * gsel Hs y) (Ioi 0) ∧
      (μ ≠ 2 → ∫ y in Ioi 0, y * gsel Hs y = -(1 / (ε * (2 - μ)))) := by
  have hF := Nanofluid.Shifted.drift_linear 0
  have hg := (prop4_S0 hε le_rfl).2.1
  obtain ⟨hW, hint⟩ := W_tendsto hF hε hg.sol (Or.inr (by simp)) hg.fast hHs
    (Or.inl (by rw [hs0]; norm_num)) hso
  have hon : EqOn (-fun ξ => rho (fun ξ => ξ + 0) ε ξ * (ξ * exp (-(ε / 2 * ξ ^ 2))) * Hs ξ)
      (fun y => y * gsel Hs y) (Ioi 0) := fun y hy => by
    simp only [Pi.neg_apply, gsel, max_eq_left (le_of_lt hy)]
    rw [rho_phi1 (le_of_lt hy)]; ring
  refine ⟨hint.neg.congr_fun hon measurableSet_Ioi, fun hμ2 => ?_⟩
  have heq := inner_eq hF.cont hε hμ2 hg.sol hg.zero hHs hW hint
  rw [← setIntegral_congr_fun measurableSet_Ioi hon]
  simp only [Pi.neg_apply, integral_neg]
  rw [heq, hs0]
  simp

end Selected

/-! ### The start-up solution -/

section Startup

variable {μ : ℝ} {Hs Hs' : ℝ → ℝ}

/-- The explicit start-up solution `H(t, ξ) = H_sel(ξ) + e^{qt} U(t, ξ)`, `q = εμ`, with initial
value `U(0, ·) = -H_sel`. -/
noncomputable def Hst (ε μ : ℝ) (Hs : ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  Hs ξ + exp (ε * μ * t) * U ε (gsel Hs) t ξ

lemma tendsto_tau_zero (hε : 0 < ε) : Tendsto (tau ε) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (tau ε) := by unfold tau; fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa [tau] using this
  · filter_upwards [self_mem_nhdsWithin] with t ht using tau_pos hε ht

lemma tau_ge (hε : 0 < ε) (t : ℝ) : t ≤ tau ε t := by
  unfold tau
  rw [le_div_iff₀ (by positivity)]
  linarith [add_one_le_exp (2 * ε * t)]

/-- **Existence for the cold start-up problem (4.4), `F = ξ`.** `H = Hst` is a classical solution
of `H_t = H'' + εξH' + εμH` on `(0, ∞) × [0, ∞)` with `H(t, 0) = 1`, and it starts from the cold
state: `H(t, ξ) → 0` as `t → 0⁺` for every `ξ > 0`, and `∫₀ᴸ ρ H(t)² → 0` for every `L ≥ 0`. -/
theorem startup_exists (hε : 0 < ε) (hμ : 0 ≤ μ) (hHs : IsSol (fun ξ => ξ + 0) ε μ Hs Hs')
    (hs0 : Hs 0 = 1) (hso : Hs =o[atTop] fun ξ => (ξ + 0) ^ (-μ)) :
    (∀ t, 0 < t → ∀ ξ ∈ Ici (0:ℝ),
      HasDerivWithinAt (Hst ε μ Hs t) (Hs' ξ + exp (ε * μ * t) * Ux ε (gsel Hs) t ξ) (Ici 0) ξ ∧
      HasDerivWithinAt (fun ξ => Hs' ξ + exp (ε * μ * t) * Ux ε (gsel Hs) t ξ)
        (-(ε * (ξ + 0) * Hs' ξ) - ε * μ * Hs ξ + exp (ε * μ * t) * Uxx ε (gsel Hs) t ξ)
        (Ici 0) ξ ∧
      HasDerivAt (fun s => Hst ε μ Hs s ξ)
        (ε * μ * exp (ε * μ * t) * U ε (gsel Hs) t ξ +
          exp (ε * μ * t) * (Uxx ε (gsel Hs) t ξ + ε * ξ * Ux ε (gsel Hs) t ξ)) t ∧
      ε * μ * exp (ε * μ * t) * U ε (gsel Hs) t ξ +
          exp (ε * μ * t) * (Uxx ε (gsel Hs) t ξ + ε * ξ * Ux ε (gsel Hs) t ξ) =
        (-(ε * (ξ + 0) * Hs' ξ) - ε * μ * Hs ξ + exp (ε * μ * t) * Uxx ε (gsel Hs) t ξ) +
        ε * (ξ + 0) * (Hs' ξ + exp (ε * μ * t) * Ux ε (gsel Hs) t ξ) +
        ε * μ * Hst ε μ Hs t ξ) ∧
    (∀ t, 0 < t → Hst ε μ Hs t 0 = 1) ∧
    (∀ ξ, 0 < ξ → Tendsto (fun t => Hst ε μ Hs t ξ) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ L, 0 ≤ L → Tendsto (fun t => ∫ ξ in (0:ℝ)..L, rho (fun ξ => ξ + 0) ε ξ *
      Hst ε μ Hs t ξ ^ 2) (𝓝[>] 0) (𝓝 0)) := by
  have hgc := continuous_gsel hHs
  obtain ⟨M, hM⟩ := gsel_bounded hHs hμ hso
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl)
  -- pointwise initial trace
  have htrace : ∀ ξ, 0 < ξ → Tendsto (fun t => Hst ε μ Hs t ξ) (𝓝[>] 0) (𝓝 0) := by
    intro ξ hξ
    have hx : Tendsto (fun t => ξ * exp (ε * t)) (𝓝[>] 0) (𝓝 ξ) := by
      have hc : Continuous fun t : ℝ => ξ * exp (ε * t) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using this
    have hv := tendsto_heatDir_trace hgc hM hξ (tendsto_tau_zero hε) hx
    have he : Tendsto (fun t => exp (ε * μ * t)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      have hc : Continuous fun t : ℝ => exp (ε * μ * t) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using this
    have h := tendsto_const_nhds (x := Hs ξ) |>.add (he.mul hv)
    rw [one_mul, gsel, max_eq_left hξ.le, add_neg_cancel] at h
    exact h
  refine ⟨fun t ht ξ hξ => ?_, fun t ht => ?_, htrace, fun L hL => ?_⟩
  · have hUx := hasDerivAt_U_x hε hgc hM ht ξ
    have hUxx := hasDerivAt_U_xx hε hgc hM ht ξ
    have hUt := hasDerivAt_U_t hε hgc hM ht ξ
    refine ⟨(hHs ξ hξ).1.add (hUx.hasDerivWithinAt.const_mul _),
      (hHs ξ hξ).2.add (hUxx.hasDerivWithinAt.const_mul _), ?_, ?_⟩
    · have hexp : HasDerivAt (fun s => exp (ε * μ * s)) (ε * μ * exp (ε * μ * t)) t := by
        have := ((hasDerivAt_id t).const_mul (ε * μ)).exp
        exact this.congr_deriv (by simp; ring)
      exact ((hexp.mul hUt).const_add (Hs ξ)).congr_deriv (by ring)
    · simp only [Hst]; ring
  · simp [Hst, U_zero, hs0]
  · -- the `L²_ρ` trace on `[0, L]`, by dominated convergence
    have hρc : Continuous (rho (fun ξ => ξ + 0) ε) :=
      continuous_rho (Nanofluid.Shifted.drift_linear 0).cont
    set C := M + exp (ε * μ) * M with hC
    have hbd : ∀ t ∈ Ioo (0:ℝ) 1, ∀ ξ, 0 ≤ ξ → |Hst ε μ Hs t ξ| ≤ C := by
      intro t ht ξ hξ
      have h1 : |Hs ξ| ≤ M := by have := hM ξ hξ; rwa [gsel, abs_neg, max_eq_left hξ] at this
      have h2 := abs_heatDir_le_sup hM (tau_pos hε ht.1)
        (mul_nonneg hξ (exp_pos (ε * t)).le)
      have h3 : exp (ε * μ * t) ≤ exp (ε * μ) := exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_left ht.2.le (mul_nonneg hε.le hμ)])
      calc |Hst ε μ Hs t ξ| ≤ |Hs ξ| + exp (ε * μ * t) * |U ε (gsel Hs) t ξ| := by
            rw [Hst]; refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_pos (exp_pos _)]
        _ ≤ M + exp (ε * μ) * M :=
            add_le_add h1 (mul_le_mul h3 h2 (abs_nonneg _) (exp_pos _).le)
    have hcont : ∀ t, 0 < t → ContinuousOn (Hst ε μ Hs t) (Ici 0) := fun t ht =>
      hHs.continuousOn.1.add (continuousOn_const.mul
        (fun ξ _ => (hasDerivAt_U_x hε hgc hM ht ξ).continuousAt.continuousWithinAt))
    have hsub : Ι (0:ℝ) L ⊆ Ici 0 := by rw [uIoc_of_le hL]; exact fun x hx => le_of_lt hx.1
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := 0) (b := L) (l := 𝓝[>] (0:ℝ))
      (F := fun t ξ => rho (fun ξ => ξ + 0) ε ξ * Hst ε μ Hs t ξ ^ 2)
      (f := fun _ => 0) (fun ξ => rho (fun ξ => ξ + 0) ε ξ * C ^ 2)
      (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact ((hρc.continuousOn.mul ((hcont t ht).pow 2)).mono hsub).aestronglyMeasurable
          measurableSet_uIoc)
      (by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
        refine Eventually.of_forall fun ξ hξ => ?_
        have hξ0 : 0 ≤ ξ := mem_Ici.mp (hsub hξ)
        have hρp : 0 < rho (fun ξ => ξ + 0) ε ξ := exp_pos _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hρp, abs_pow]
        refine mul_le_mul_of_nonneg_left ?_ hρp.le
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd t ht ξ hξ0) 2)
      ((hρc.mul continuous_const).intervalIntegrable _ _)
      (Eventually.of_forall fun ξ hξ => by
        have hξ0 : 0 < ξ := by rw [uIoc_of_le hL] at hξ; exact hξ.1
        have := ((htrace ξ hξ0).pow 2).const_mul (rho (fun ξ => ξ + 0) ε ξ)
        simpa using this)
    simpa using h

/-- **Prop. 4(1) and Prop. 5(2) on the half-line, `F = ξ`: rate of convergence.** With `q = εμ`
and `q₁ = 2ε`, for `t ≥ ln 2/(2ε)` and `ξ ≥ 0`,
`|H(t, ξ) - H_sel(ξ)| ≤ C ξ e^{-(q₁ - q) t}`. For `μ < 2` the start-up solution converges to
`H_sel`, uniformly on compact sets, at the rate of the paper. -/
theorem startup_rate (hε : 0 < ε) (hHs : IsSol (fun ξ => ξ + 0) ε μ Hs Hs')
    (hs0 : Hs 0 = 1) (hso : Hs =o[atTop] fun ξ => (ξ + 0) ^ (-μ)) :
    ∃ C, ∀ t, log 2 / (2 * ε) ≤ t → ∀ ξ, 0 ≤ ξ →
      |Hst ε μ Hs t ξ - Hs ξ| ≤ C * ξ * exp (-(2 * ε - ε * μ) * t) := by
  have hg1 := (moment_gsel hε hHs hs0 hso).1
  set M₁ := ∫ y in Ioi 0, |y * gsel Hs y| with hM₁
  have hM₁0 : 0 ≤ M₁ := setIntegral_nonneg measurableSet_Ioi fun y _ => abs_nonneg _
  have hpe : 0 < √(π / ε) := sqrt_pos.mpr (by positivity)
  refine ⟨4 * ε * (√(π / ε))⁻¹ * M₁, fun t ht ξ hξ => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by have := log_pos one_lt_two; positivity) ht
  set e := exp (ε * t) with he
  have he0 : 0 < e := exp_pos _
  have he2 : exp (2 * ε * t) = e ^ 2 := by rw [he, ← exp_nat_mul]; ring_nf
  have h2 : 2 ≤ e ^ 2 := by
    have := (div_le_iff₀ (by positivity : (0:ℝ) < 2 * ε)).mp ht
    rw [← he2]
    calc (2:ℝ) = exp (log 2) := (exp_log two_pos).symm
      _ ≤ exp (2 * ε * t) := exp_le_exp.mpr (by linarith)
  set τ := tau ε t with hτ
  have hτ0 : 0 < τ := tau_pos hε ht0
  set τ₀ := e ^ 2 / (4 * ε) with hτ₀
  have hτ₀0 : 0 < τ₀ := by positivity
  have hττ₀ : τ₀ ≤ τ := by
    rw [hτ, tau, he2, hτ₀, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hA : A τ ≤ (√(π / ε) * e)⁻¹ := by
    refine (A_anti hτ₀0 hττ₀).trans (le_of_eq ?_)
    rw [A, hτ₀, show 4 * π * (e ^ 2 / (4 * ε)) = π / ε * e ^ 2 by field_simp,
      sqrt_mul (by positivity), sqrt_sq he0.le]
  have hinv : 1 / τ ≤ 4 * ε / e ^ 2 := by
    rw [one_div_le (by positivity) (by positivity), one_div_div]
    exact hττ₀
  have hU := abs_heatDir_le hg1 hτ0 (mul_nonneg hξ he0.le)
  have hexp : exp (-(2 * ε - ε * μ) * t) = exp (ε * μ * t) / e ^ 2 := by
    rw [← he2, ← exp_sub]; ring_nf
  have hdiff : Hst ε μ Hs t ξ - Hs ξ = exp (ε * μ * t) * U ε (gsel Hs) t ξ := by
    rw [Hst]; ring
  rw [hdiff, abs_mul, abs_of_pos (exp_pos _), hexp]
  have hU' : |U ε (gsel Hs) t ξ| ≤ (√(π / ε) * e)⁻¹ * (ξ * e * (4 * ε / e ^ 2)) * M₁ := by
    refine hU.trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul hA ?_ (by positivity) (by positivity)) hM₁0
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  calc exp (ε * μ * t) * |U ε (gsel Hs) t ξ|
      ≤ exp (ε * μ * t) * ((√(π / ε) * e)⁻¹ * (ξ * e * (4 * ε / e ^ 2)) * M₁) :=
        mul_le_mul_of_nonneg_left hU' (exp_pos _).le
    _ = 4 * ε * (√(π / ε))⁻¹ * M₁ * ξ * (exp (ε * μ * t) / e ^ 2) := by
        field_simp

lemma tendsto_ratio (hε : 0 < ε) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun t => ξ * exp (ε * t) / √(tau ε t)) atTop (𝓝 (ξ * √(2 * ε))) := by
  have hlim : Tendsto (fun t => √(2 * ε * ξ ^ 2 / (1 - exp (-(2 * ε * t))))) atTop
      (𝓝 (ξ * √(2 * ε))) := by
    have h0 : Tendsto (fun t => exp (-(2 * ε * t))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by positivity)))
    have h1 : Tendsto (fun t => 2 * ε * ξ ^ 2 / (1 - exp (-(2 * ε * t)))) atTop
        (𝓝 (2 * ε * ξ ^ 2 / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub h0) (by norm_num)
    have hv : √(2 * ε * ξ ^ 2 / (1 - 0)) = ξ * √(2 * ε) := by
      rw [sub_zero, div_one, show 2 * ε * ξ ^ 2 = ξ ^ 2 * (2 * ε) by ring,
        sqrt_mul (sq_nonneg _), sqrt_sq hξ.le]
    have h2 := h1.sqrt
    rw [hv] at h2
    exact h2
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hτ := tau_pos hε ht
  have hpos : 0 ≤ ξ * exp (ε * t) / √(tau ε t) := by positivity
  rw [← sqrt_sq hpos, div_pow, sq_sqrt hτ.le]
  congr 1
  have hE : exp (-(2 * ε * t)) * exp (2 * ε * t) = 1 := by rw [← exp_add]; simp
  have he2 : exp (ε * t) ^ 2 = exp (2 * ε * t) := by rw [← exp_nat_mul]; ring_nf
  have h1 : 1 < exp (2 * ε * t) := by
    have := add_one_lt_exp (by positivity : 2 * ε * t ≠ 0); nlinarith [mul_pos hε ht]
  have h2 : exp (-(2 * ε * t)) < 1 := by rw [exp_neg]; exact inv_lt_one_of_one_lt₀ h1
  rw [tau, mul_pow, he2]
  have hne : exp (2 * ε * t) - 1 ≠ 0 := by linarith
  have hne2 : 1 - exp (-(2 * ε * t)) ≠ 0 := by linarith
  field_simp
  nlinarith [hE]

/-- **Prop. 4(3) on the half-line, `F = ξ`: exact asymptotics.** For `μ ≠ 2` and every `ξ > 0`,
`e^{(q₁ - q) t} (H(t, ξ) - H_sel(ξ)) → -κ ξ e^{-εξ²/2}` with `κ = (4π)^{-1/2}(2ε)^{3/2}/(ε(2 - μ))`.
The limit is a nonzero multiple of the ground state `φ₁ = ξ e^{-εξ²/2}`. Hence for `q < q₁` the rate
`e^{-(q₁ - q)t}` is sharp. For `q > q₁` the deviation grows like `e^{(q - q₁)t}` at every
`ξ > 0`. -/
theorem startup_asymp (hε : 0 < ε) (hμ2 : μ ≠ 2) (hHs : IsSol (fun ξ => ξ + 0) ε μ Hs Hs')
    (hs0 : Hs 0 = 1) (hso : Hs =o[atTop] fun ξ => (ξ + 0) ^ (-μ)) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun t => exp ((2 * ε - ε * μ) * t) * (Hst ε μ Hs t ξ - Hs ξ)) atTop
      (𝓝 (-(A 1 * √(2 * ε) ^ 3 / (ε * (2 - μ))) * (ξ * exp (-(ε / 2 * ξ ^ 2))))) := by
  obtain ⟨hg1, hmom⟩ := moment_gsel hε hHs hs0 hso
  have hgc := continuous_gsel hHs
  have hτtop : Tendsto (tau ε) atTop atTop := tendsto_atTop_mono (tau_ge hε) tendsto_id
  have hr := tendsto_ratio hε hξ
  have L1 := tendsto_heatDir_asymp hgc hg1 hτtop
    (Eventually.of_forall fun t => by positivity : ∀ᶠ t in atTop, 0 < ξ * exp (ε * t)) hr
  have L2 : Tendsto (fun t => (ξ * exp (ε * t) / √(tau ε t)) ^ 3 / ξ ^ 2) atTop
      (𝓝 ((ξ * √(2 * ε)) ^ 3 / ξ ^ 2)) := (hr.pow 3).div_const _
  have h := L1.mul L2
  rw [hmom hμ2] at h
  have hval : rexp (-(ξ * √(2 * ε)) ^ 2 / 4) * (A 1 * -(1 / (ε * (2 - μ)))) *
      ((ξ * √(2 * ε)) ^ 3 / ξ ^ 2) =
      -(A 1 * √(2 * ε) ^ 3 / (ε * (2 - μ))) * (ξ * exp (-(ε / 2 * ξ ^ 2))) := by
    have hs : √(2 * ε) ^ 2 = 2 * ε := sq_sqrt (by positivity)
    have hex : -(ξ * √(2 * ε)) ^ 2 / 4 = -(ε / 2 * ξ ^ 2) := by rw [mul_pow, hs]; ring
    have h2μ : (2 - μ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ2)
    rw [hex]
    field_simp
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hτ := tau_pos hε ht
  have hs := sqrt_pos.mpr hτ
  have hss : √(tau ε t) ^ 2 = tau ε t := sq_sqrt hτ.le
  have he := exp_pos (ε * t)
  have hX : 0 < ξ * exp (ε * t) := by positivity
  have hexp : exp ((2 * ε - ε * μ) * t) * exp (ε * μ * t) = exp (ε * t) ^ 2 := by
    rw [← exp_add, ← exp_nat_mul]; ring_nf
  simp only [Hst, add_sub_cancel_left, U]
  rw [← mul_assoc, hexp]
  generalize heatDir (gsel Hs) (tau ε t) (ξ * exp (ε * t)) = hv
  generalize hsd : √(tau ε t) = s at hss hs ⊢
  rw [← hss]
  field_simp

end Startup

/-- **Proposition 4 (start-up selection) on the half-line for `F = ξ`, unconditional.** Let
`ε > 0`, `q = εμ` with `μ ≥ 0` not a resonance (`μ ∉ {2, 4, 6, …}`), and `q₁ = 2ε`. Then the
selected solution `H_sel` exists, and the cold start-up problem (4.4) has a classical solution
`H` on `(0, ∞) × [0, ∞)` with `H(t, 0) = 1`, cold initial state (pointwise for `ξ > 0` and in
`L²_ρ(0, L)`), such that
* `|H(t, ξ) - H_sel(ξ)| ≤ C ξ e^{-(q₁ - q)t}` for `t ≥ ln 2/(2ε)`;
* `e^{(q₁ - q)t}(H(t, ξ) - H_sel(ξ)) → κ ξ e^{-εξ²/2}` for every `ξ > 0`, with `κ ≠ 0`;
* for `q < q₁`, `H(t, ξ) → H_sel(ξ)` for every `ξ ≥ 0`;
* for `q > q₁`, `|H(t, ξ) - H_sel(ξ)| → ∞` for every `ξ > 0`. -/
theorem prop4_halfline_S0 {μ : ℝ} (hε : 0 < ε) (hμ : 0 ≤ μ) (hres : ∀ k : ℕ, μ ≠ 2 * (k + 1)) :
    ∃ Hs Hs' : ℝ → ℝ, IsSol (fun ξ => ξ + 0) ε μ Hs Hs' ∧ Hs 0 = 1 ∧
      (Hs =o[atTop] fun ξ => (ξ + 0) ^ (-μ)) ∧
    ∃ H Hx Hxx Ht : ℝ → ℝ → ℝ,
      (∀ t, 0 < t → ∀ ξ ∈ Ici (0:ℝ), HasDerivWithinAt (H t) (Hx t ξ) (Ici 0) ξ ∧
        HasDerivWithinAt (Hx t) (Hxx t ξ) (Ici 0) ξ ∧ HasDerivAt (fun s => H s ξ) (Ht t ξ) t ∧
        Ht t ξ = Hxx t ξ + ε * (ξ + 0) * Hx t ξ + ε * μ * H t ξ) ∧
      (∀ t, 0 < t → H t 0 = 1) ∧
      (∀ ξ, 0 < ξ → Tendsto (fun t => H t ξ) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ L, 0 ≤ L → Tendsto (fun t => ∫ ξ in (0:ℝ)..L, rho (fun ξ => ξ + 0) ε ξ * H t ξ ^ 2)
        (𝓝[>] 0) (𝓝 0)) ∧
      (∃ C, ∀ t, log 2 / (2 * ε) ≤ t → ∀ ξ, 0 ≤ ξ →
        |H t ξ - Hs ξ| ≤ C * ξ * exp (-(2 * ε - ε * μ) * t)) ∧
      (∃ κ ≠ 0, ∀ ξ, 0 < ξ → Tendsto (fun t => exp ((2 * ε - ε * μ) * t) * (H t ξ - Hs ξ))
        atTop (𝓝 (κ * (ξ * exp (-(ε / 2 * ξ ^ 2)))))) ∧
      (μ < 2 → ∀ ξ, 0 ≤ ξ → Tendsto (fun t => H t ξ) atTop (𝓝 (Hs ξ))) ∧
      (2 < μ → ∀ ξ, 0 < ξ → Tendsto (fun t => |H t ξ - Hs ξ|) atTop atTop) := by
  have hsel := (Nanofluid.HermiteAll.prop5_S0_all (c := ε) (D := 1) hε one_pos hμ).2 hres
  simp only [div_one] at hsel
  obtain ⟨Hs, Hs', hHs, hs0, hso, -, -⟩ := hsel
  have hμ2 : μ ≠ 2 := by have := hres 0; norm_num at this; exact this
  obtain ⟨hpde, hbc, htr, hL2⟩ := startup_exists hε hμ hHs hs0 hso
  obtain ⟨C, hC⟩ := startup_rate hε hHs hs0 hso
  set κ := -(A 1 * √(2 * ε) ^ 3 / (ε * (2 - μ))) with hκ
  have hκ0 : κ ≠ 0 := by
    have h1 := A_pos one_pos
    have h2 : 0 < √(2 * ε) := sqrt_pos.mpr (by positivity)
    have h3 : ε * (2 - μ) ≠ 0 := mul_ne_zero hε.ne' (sub_ne_zero.mpr (Ne.symm hμ2))
    rw [hκ, neg_ne_zero]
    exact div_ne_zero (by positivity) h3
  refine ⟨Hs, Hs', hHs, hs0, hso, Hst ε μ Hs,
    fun t ξ => Hs' ξ + exp (ε * μ * t) * Ux ε (gsel Hs) t ξ,
    fun t ξ => -(ε * (ξ + 0) * Hs' ξ) - ε * μ * Hs ξ + exp (ε * μ * t) * Uxx ε (gsel Hs) t ξ,
    fun t ξ => ε * μ * exp (ε * μ * t) * U ε (gsel Hs) t ξ +
      exp (ε * μ * t) * (Uxx ε (gsel Hs) t ξ + ε * ξ * Ux ε (gsel Hs) t ξ),
    fun t ht ξ hξ => hpde t ht ξ hξ, hbc, htr, hL2, ⟨C, hC⟩,
    ⟨κ, hκ0, fun ξ hξ => startup_asymp hε hμ2 hHs hs0 hso hξ⟩, fun h2 ξ hξ => ?_,
    fun h2 ξ hξ => ?_⟩
  · -- convergence for `μ < 2`
    have hdec : Tendsto (fun t => C * ξ * exp (-(2 * ε - ε * μ) * t)) atTop (𝓝 0) := by
      have hk : 0 < 2 * ε - ε * μ := by nlinarith
      have h0 : Tendsto (fun t => exp (-(2 * ε - ε * μ) * t)) atTop (𝓝 0) :=
        (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)).congr fun t => by
          simp only [Function.comp_apply, id, neg_mul]
      simpa using h0.const_mul (C * ξ)
    have h := squeeze_zero_norm' (eventually_atTop.mpr ⟨log 2 / (2 * ε), fun t ht => by
      rw [Real.norm_eq_abs]; exact hC t ht ξ hξ⟩) hdec
    have := h.add (tendsto_const_nhds (x := Hs ξ))
    simpa using this
  · -- growth for `μ > 2`
    have hlim := (startup_asymp hε hμ2 hHs hs0 hso hξ).abs
    have hpos : 0 < |κ * (ξ * exp (-(ε / 2 * ξ ^ 2)))| :=
      abs_pos.mpr (mul_ne_zero hκ0 (mul_pos hξ (exp_pos _)).ne')
    have hgrow : Tendsto (fun t => exp ((ε * μ - 2 * ε) * t)) atTop atTop :=
      tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by nlinarith))
    refine (hlim.pos_mul_atTop hpos hgrow).congr fun t => ?_
    simp only [abs_mul, abs_of_pos (exp_pos _)]
    rw [mul_comm, ← mul_assoc, ← exp_add, show (ε * μ - 2 * ε) * t + (2 * ε - ε * μ) * t = 0 by
      ring, exp_zero, one_mul]

end Nanofluid.Explicit
