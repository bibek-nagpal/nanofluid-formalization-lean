/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import NanofluidFormal.ModeBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
Formalization of `paper/main.tex`, Proposition 2(b) (curved stretching sheet):

  Let `F ∈ C²[0,∞)` with `F(0) ≥ 0`, `F' ≥ 0`, `F → F∞` and `F'' ∈ L¹`, and
  `Ψ(ξ) = ½ ∫₀^ξ (1 + εκF)/R`.  Every nontrivial solution of `H'' + ((1+εκF)/R) H' + qH = 0`
  satisfies `c₁ e^{-Ψ} ≤ (H² + H'²/q)^{1/2} ≤ c₂ e^{-Ψ}` for `ξ ≥ ξ₀`;
  `e^{-Ψ} ≤ (κ/R)^{a₀/2}`, `a₀ = 1 + εκF(0)`; and if `F∞ - F = O(R^{-γ})`, `γ > 0`, then
  `e^{-Ψ} ≍ R^{-a∞/2}`, `a∞ = 1 + εκF∞`.  In particular every solution tends to zero.

Proof (as in the paper): `H = e^{-Ψ} w` gives `w'' + Q w = 0`, `Q = q - p²/4 - p'/2 → q`; the
energy `𝓕 = w'² + Q w²` satisfies `𝓕' = Q' w²` and `|𝓕'| ≤ (2/q)|Q'| 𝓕` once `Q ≥ q/2`;
`|Q'|` has the integrable majorant `(1 + 2/κ)(εF' + A/R²) + ε|F''|`.
-/

@[expose] public section

open Filter Topology Set Asymptotics Real MeasureTheory

namespace Nanofluid.Modes

open Nanofluid.Asymptotic Nanofluid.FarField

/-- Monotonicity on `(a, ∞)` from a nonnegative derivative. -/
lemma monotoneOn_Ioi_of_hasDerivAt {g g' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x) (hnn : ∀ x ∈ Ioi a, 0 ≤ g' x) :
    MonotoneOn g (Ioi a) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi a)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]; intro x hx; rw [(hd x hx).deriv]; exact hnn x hx

/-- Hypotheses of Proposition 2(b) on the curved-sheet flow `F`. -/
structure SheetFlow (F F' F'' : ℝ → ℝ) (Finf : ℝ) : Prop where
  cont : ContinuousOn F (Ici 0)
  hasDeriv : ∀ x ∈ Ioi (0:ℝ), HasDerivAt F (F' x) x
  hasDeriv2 : ∀ x ∈ Ioi (0:ℝ), HasDerivAt F' (F'' x) x
  cont2 : ContinuousOn F'' (Ioi 0)
  nonneg : 0 ≤ F 0
  deriv_nonneg : ∀ x ∈ Ioi (0:ℝ), 0 ≤ F' x
  tendsto : Tendsto F atTop (𝓝 Finf)
  integrable2 : IntegrableOn F'' (Ioi 0)

/-- `Ψ(ξ) = ½ ∫₀^ξ (1 + εκF)/R`. -/
noncomputable def Psi (F : ℝ → ℝ) (ε κ x : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..x, (1 + ε * κ * F t) / (t + κ)) / 2

variable {F F' F'' : ℝ → ℝ} {Finf : ℝ}

lemma SheetFlow.monotoneOn (hF : SheetFlow F F' F'' Finf) : MonotoneOn F (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hF.cont
  · rw [interior_Ici]
    exact fun x hx => (hF.hasDeriv x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]; intro x hx; rw [(hF.hasDeriv x hx).deriv]; exact hF.deriv_nonneg x hx

lemma SheetFlow.ge_F0 (hF : SheetFlow F F' F'' Finf) {x : ℝ} (hx : 0 ≤ x) : F 0 ≤ F x :=
  hF.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

lemma SheetFlow.le_Finf (hF : SheetFlow F F' F'' Finf) {x : ℝ} (hx : 0 ≤ x) : F x ≤ Finf :=
  ge_of_tendsto hF.tendsto (eventually_atTop.mpr ⟨x, fun y hy =>
    hF.monotoneOn (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hy)) hy⟩)

/-- `F' → 0` (since `F'` has a limit, `F'' ∈ L¹`, and `F` is bounded). -/
lemma SheetFlow.deriv_tendsto (hF : SheetFlow F F' F'' Finf) : Tendsto F' atTop (𝓝 0) := by
  have hint1 : IntegrableOn F'' (Ioi 1) := hF.integrable2.mono_set (Ioi_subset_Ioi zero_le_one)
  have hFTC : ∀ x, 1 ≤ x → F' x = F' 1 + ∫ t in (1:ℝ)..x, F'' t := by
    intro x hx
    have hsub : Icc 1 x ⊆ Ioi (0:ℝ) := fun t ht => mem_Ioi.mpr (by linarith [ht.1])
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
      (fun t ht => (hF.hasDeriv2 t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hF.hasDeriv2 t (hsub (Ioo_subset_Icc_self ht)))
      ((hF.cont2.mono hsub).intervalIntegrable_of_Icc hx)
    linarith
  have hlim : Tendsto F' atTop (𝓝 (F' 1 + ∫ t in Ioi (1:ℝ), F'' t)) := by
    have := (intervalIntegral_tendsto_integral_Ioi 1 hint1 tendsto_id).const_add (F' 1)
    exact this.congr' (eventually_atTop.mpr ⟨1, fun x hx => (hFTC x hx).symm⟩)
  by_cases hL : F' 1 + ∫ t in Ioi (1:ℝ), F'' t = 0
  · rwa [hL] at hlim
  · exfalso
    exact not_tendsto_zero_of_deriv hL (H := fun x => F x - Finf)
      (fun x hx => (hF.hasDeriv x hx).sub_const Finf) hlim
      (by simpa using hF.tendsto.sub_const Finf)

/-- Continuity and derivative of `Ψ`. -/
lemma psi_props (hc : ContinuousOn F (Ici 0)) {ε κ : ℝ} (hκ : 0 < κ) :
    ContinuousOn (Psi F ε κ) (Ici 0) ∧
      ∀ x ∈ Ioi (0:ℝ), HasDerivAt (Psi F ε κ) ((1 + ε * κ * F x) / (x + κ) / 2) x := by
  set p : ℝ → ℝ := fun t => (1 + ε * κ * F t) / (t + κ) with hpdef
  have hpc : ContinuousOn p (Ici 0) :=
    (continuousOn_const.add (continuousOn_const.mul hc)).div (continuousOn_id.add continuousOn_const)
      (fun t ht => by have := mem_Ici.mp ht; show t + κ ≠ 0; exact ne_of_gt (by linarith))
  set pe : ℝ → ℝ := fun t => p (max t 0) with hpe
  have hpec : Continuous pe :=
    hpc.comp_continuous (continuous_id.max continuous_const) (fun t => mem_Ici.mpr (le_max_right _ _))
  have hPsi : ∀ x, 0 ≤ x → Psi F ε κ x = (∫ t in (0:ℝ)..x, pe t) / 2 := by
    intro x hx
    simp only [Psi]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx] at ht
    simp only [hpe, hpdef, max_eq_left ht.1]
  have hprim : Continuous fun x => (∫ t in (0:ℝ)..x, pe t) / 2 :=
    (continuous_iff_continuousAt.2 fun x =>
      (hpec.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt).div_const 2
  refine ⟨hprim.continuousOn.congr fun x hx => hPsi x (mem_Ici.mp hx), fun x hx => ?_⟩
  have hx0 := mem_Ioi.mp hx
  have h := (hpec.integral_hasStrictDerivAt 0 x).hasDerivAt.div_const 2
  have e : pe x = p x := by simp only [hpe, max_eq_left hx0.le]
  rw [e] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx0] with y hy
  exact hPsi y (le_of_lt hy)

@[simp] lemma Psi_zero (F : ℝ → ℝ) (ε κ : ℝ) : Psi F ε κ 0 = 0 := by simp [Psi]

/-- Uniqueness: a solution of `H'' + pH' + qH = 0` with bounded `p` vanishing together with its
derivative at one point vanishes identically on `(0, ∞)`. -/
lemma eq_zero_of_zero_at {H H' H'' p : ℝ → ℝ} {q P x₀ : ℝ} (hP : ∀ x ∈ Ioi (0:ℝ), |p x| ≤ P)
    (hH : ∀ x ∈ Ioi (0:ℝ), HasDerivAt H (H' x) x)
    (hH' : ∀ x ∈ Ioi (0:ℝ), HasDerivAt H' (H'' x) x)
    (hode : ∀ x ∈ Ioi (0:ℝ), H'' x + p x * H' x + q * H x = 0)
    (hx₀ : 0 < x₀) (h0 : H x₀ = 0) (h1 : H' x₀ = 0) : ∀ x ∈ Ioi (0:ℝ), H x = 0 := by
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP x₀ hx₀)
  set K := 1 + |q| + 2 * P with hK
  set N : ℝ → ℝ := fun x => H x * H x + H' x * H' x with hN
  set N' : ℝ → ℝ := fun x => 2 * H x * H' x + 2 * H' x * (-(p x * H' x) - q * H x) with hN'
  have hNd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt N (N' x) x := fun x hx => by
    have h := ((hH x hx).fun_mul (hH x hx)).fun_add ((hH' x hx).fun_mul (hH' x hx))
    refine h.congr_deriv ?_
    have : H'' x = -(p x * H' x) - q * H x := by linarith [hode x hx]
    simp only [hN', this]; ring
  have hbound : ∀ x ∈ Ioi (0:ℝ), |N' x| ≤ K * N x := fun x hx => by
    have hp := hP x hx
    have e1 : |2 * H x * H' x| ≤ N x := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (H x + H' x), sq_nonneg (H x - H' x)]
    have e2 : |2 * q * H x * H' x| ≤ |q| * N x := by
      rw [show 2 * q * H x * H' x = q * (2 * H x * H' x) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left e1 (abs_nonneg q)
    have e3 : |2 * p x * (H' x * H' x)| ≤ 2 * P * N x := by
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_self_nonneg (H' x)), abs_two]
      have : H' x * H' x ≤ N x := by simp only [hN]; nlinarith [mul_self_nonneg (H x)]
      calc 2 * |p x| * (H' x * H' x) ≤ 2 * P * (H' x * H' x) := by
            gcongr; exact mul_self_nonneg _
        _ ≤ 2 * P * N x := by gcongr
    have : N' x = 2 * H x * H' x - 2 * p x * (H' x * H' x) - 2 * q * H x * H' x := by
      simp only [hN']; ring
    rw [this, hK]
    calc |2 * H x * H' x - 2 * p x * (H' x * H' x) - 2 * q * H x * H' x|
        ≤ |2 * H x * H' x| + |2 * p x * (H' x * H' x)| + |2 * q * H x * H' x| := by
          have := abs_sub (2 * H x * H' x - 2 * p x * (H' x * H' x)) (2 * q * H x * H' x)
          have := abs_sub (2 * H x * H' x) (2 * p x * (H' x * H' x))
          linarith
      _ ≤ N x + 2 * P * N x + |q| * N x := by linarith
      _ = (1 + |q| + 2 * P) * N x := by ring
  have hNnn : ∀ x, 0 ≤ N x := fun x => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hNx₀ : N x₀ = 0 := by simp [hN, h0, h1]
  -- `N e^{-Kx}` is nonincreasing and `N e^{Kx}` nondecreasing on `(0, ∞)`
  have hdec : MonotoneOn (fun x => -(N x * exp (-(K * x)))) (Ioi 0) := by
    refine monotoneOn_Ioi_of_hasDerivAt
      (g' := fun x => -(N' x * exp (-(K * x)) + N x * (exp (-(K * x)) * -(K * 1))))
      (fun x hx => ((hNd x hx).fun_mul (((hasDerivAt_id x).const_mul K).fun_neg.exp)).fun_neg)
      (fun x hx => ?_)
    have := (le_abs_self (N' x)).trans (hbound x hx)
    have he := exp_pos (-(K * x))
    nlinarith
  have hinc : MonotoneOn (fun x => N x * exp (K * x)) (Ioi 0) := by
    refine monotoneOn_Ioi_of_hasDerivAt
      (g' := fun x => N' x * exp (K * x) + N x * (exp (K * x) * (K * 1)))
      (fun x hx => (hNd x hx).fun_mul (((hasDerivAt_id x).const_mul K).exp))
      (fun x hx => ?_)
    have := neg_abs_le (N' x) |>.trans' (by linarith [hbound x hx] : -(K * N x) ≤ -|N' x|)
    have he := exp_pos (K * x)
    nlinarith
  intro x hx
  have hNx : N x = 0 := by
    rcases le_total x₀ x with h | h
    · have := hdec (mem_Ioi.mpr hx₀) hx h
      simp only [hNx₀, zero_mul, neg_zero] at this
      have he := exp_pos (-(K * x))
      nlinarith [hNnn x]
    · have := hinc hx (mem_Ioi.mpr hx₀) h
      simp only [hNx₀, zero_mul] at this
      have he := exp_pos (K * x)
      nlinarith [hNnn x]
  have : H x * H x = 0 := by
    have := hNnn x; simp only [hN] at hNx; nlinarith [mul_self_nonneg (H' x), mul_self_nonneg (H x)]
  exact mul_self_eq_zero.mp this

set_option maxHeartbeats 1600000 in
/-- **Proposition 2(b), envelope.** For every solution there are `ξ₀ > 0` and `c₂ > 0` with
`(H² + H'²/q)^{1/2} ≤ c₂ e^{-Ψ}` on `[ξ₀, ∞)`; if the solution is nontrivial there is also
`c₁ > 0` with `c₁ e^{-Ψ} ≤ (H² + H'²/q)^{1/2}` on `[ξ₀, ∞)`. -/
theorem prop2b_envelope (hF : SheetFlow F F' F'' Finf) {ε κ q : ℝ} (hε : 0 < ε) (hκ : 0 < κ)
    (hq : 0 < q) {H H' H'' : ℝ → ℝ}
    (hH : ∀ x ∈ Ioi (0:ℝ), HasDerivAt H (H' x) x)
    (hH' : ∀ x ∈ Ioi (0:ℝ), HasDerivAt H' (H'' x) x)
    (hode : ∀ x ∈ Ioi (0:ℝ), H'' x + (1 + ε * κ * F x) / (x + κ) * H' x + q * H x = 0) :
    ∃ ξ₀ > 0, ∃ c₂ > 0,
      (∀ x, ξ₀ ≤ x → √(H x ^ 2 + H' x ^ 2 / q) ≤ c₂ * exp (-Psi F ε κ x)) ∧
      ((∃ x₁ ∈ Ioi (0:ℝ), H x₁ ≠ 0) →
        ∃ c₁ > 0, ∀ x, ξ₀ ≤ x → c₁ * exp (-Psi F ε κ x) ≤ √(H x ^ 2 + H' x ^ 2 / q)) := by
  have hεκ : 0 < ε * κ := mul_pos hε hκ
  have hFinf0 : 0 ≤ Finf := hF.nonneg.trans (hF.le_Finf le_rfl)
  set A := 1 + ε * κ * Finf with hA
  have hA1 : 1 ≤ A := by have := mul_nonneg hεκ.le hFinf0; linarith
  have hRpos : ∀ x ∈ Ioi (0:ℝ), 0 < x + κ := fun x hx => by have := mem_Ioi.mp hx; linarith
  have hFx0 : ∀ x ∈ Ioi (0:ℝ), 0 ≤ F x := fun x hx => hF.nonneg.trans (hF.ge_F0 (le_of_lt hx))
  -- `p`, `p'`, `p''`
  set p : ℝ → ℝ := fun x => (1 + ε * κ * F x) / (x + κ) with hpdef
  set p' : ℝ → ℝ := fun x => (ε * κ * F' x - p x) / (x + κ) with hp'def
  set p'' : ℝ → ℝ := fun x => (ε * κ * F'' x - 2 * p' x) / (x + κ) with hp''def
  have hpd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt p (p' x) x := fun x hx => by
    have hR := (hRpos x hx).ne'
    have h := ((hasDerivAt_const x (1:ℝ)).fun_add ((hF.hasDeriv x hx).const_mul (ε * κ))).div
      ((hasDerivAt_id x).add_const κ) hR
    refine h.congr_deriv ?_
    simp only [hp'def, hpdef, id]
    field_simp
    ring
  have hp'd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt p' (p'' x) x := fun x hx => by
    have hR := (hRpos x hx).ne'
    have h := (((hF.hasDeriv2 x hx).const_mul (ε * κ)).fun_sub (hpd x hx)).div
      ((hasDerivAt_id x).add_const κ) hR
    refine h.congr_deriv ?_
    simp only [hp''def, hp'def, id]
    field_simp
    ring
  have hp0 : ∀ x ∈ Ioi (0:ℝ), 0 ≤ p x := fun x hx => by
    have := hFx0 x hx; have := hRpos x hx
    exact div_nonneg (by positivity) this.le
  have hpA : ∀ x ∈ Ioi (0:ℝ), p x ≤ A / (x + κ) := fun x hx => by
    have := hF.le_Finf (le_of_lt hx)
    exact div_le_div_of_nonneg_right (by nlinarith) (hRpos x hx).le
  -- limits
  have hinvR : Tendsto (fun x : ℝ => (x + κ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ κ tendsto_id)
  have hplim : Tendsto p atTop (𝓝 0) := by
    have hup : Tendsto (fun x => A * (x + κ)⁻¹) atTop (𝓝 0) := by
      simpa using hinvR.const_mul A
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx using hp0 x hx
    · filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← div_eq_mul_inv]; exact hpA x hx
  have hp'lim : Tendsto p' atTop (𝓝 0) := by
    have := ((hF.deriv_tendsto.const_mul (ε * κ)).sub hplim).mul hinvR
    rw [show (ε * κ * 0 - 0) * (0:ℝ) = 0 by ring] at this
    exact this.congr fun x => by simp only [hp'def, div_eq_mul_inv]
  -- base point `ξ₀`
  set δ := min 1 q with hδ
  have hδpos : 0 < δ := lt_min one_pos hq
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((hplim.eventually (gt_mem_nhds hδpos)).and
      (hp'lim.eventually (Metric.closedBall_mem_nhds 0 (half_pos hq))))
  set ξ₀ := max X₁ 1 with hξ₀def
  have hξ₀1 : 1 ≤ ξ₀ := le_max_right _ _
  have hin : ∀ x, ξ₀ ≤ x → x ∈ Ioi (0:ℝ) := fun x hx => mem_Ioi.mpr (by linarith)
  have hpt : ∀ x, ξ₀ ≤ x → p x < δ ∧ |p' x| ≤ q / 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := hX₁ x ((le_max_left _ _).trans hx)
    exact ⟨h1, by simpa [Real.dist_eq] using h2⟩
  -- `Q = q - p²/4 - p'/2` and its derivative
  set Q : ℝ → ℝ := fun x => q - p x * p x / 4 - p' x / 2 with hQdef
  set Q' : ℝ → ℝ := fun x => -(p x * p' x) / 2 - p'' x / 2 with hQ'def
  have hQd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt Q (Q' x) x := fun x hx => by
    have h := ((hasDerivAt_const x q).fun_sub (((hpd x hx).fun_mul (hpd x hx)).div_const 4)).fun_sub
      ((hp'd x hx).div_const 2)
    refine h.congr_deriv ?_
    simp only [hQ'def]; ring
  have hQb : ∀ x, ξ₀ ≤ x → q / 2 ≤ Q x ∧ Q x ≤ 2 * q := fun x hx => by
    obtain ⟨h1, h2⟩ := hpt x hx
    have h0 := hp0 x (hin x hx)
    have hp1 : p x ≤ 1 := h1.le.trans (min_le_left _ _)
    have hpq : p x ≤ q := h1.le.trans (min_le_right _ _)
    have hpp : p x * p x ≤ 1 * q := mul_le_mul hp1 hpq h0 zero_le_one
    have := abs_le.mp h2
    have := mul_self_nonneg (p x)
    simp only [hQdef]
    constructor <;> linarith
  -- integrable majorant of `|Q'|`
  set g : ℝ → ℝ := fun x => (1 + 2 / κ) * (ε * F' x + A / (x + κ) ^ 2) + ε * |F'' x| with hgdef
  have hQ'g : ∀ x, ξ₀ ≤ x → |Q' x| ≤ g x := fun x hx => by
    have hx0 := hin x hx
    have hR := hRpos x hx0
    have hxpos : 0 < x := hx0
    have hF'0 := hF.deriv_nonneg x hx0
    have hp := hp0 x hx0
    have hpA' := hpA x hx0
    have hp1 : p x ≤ 1 := (hpt x hx).1.le.trans (min_le_left _ _)
    have hκR : κ ≤ x + κ := by linarith
    -- `|p'| ≤ εF' + A/R²`
    have h1 : |p' x| ≤ ε * F' x + A / (x + κ) ^ 2 := by
      have ha : |ε * κ * F' x - p x| ≤ ε * κ * F' x + p x := by
        rw [abs_le]; constructor <;> nlinarith [mul_nonneg hεκ.le hF'0]
      have hb : ε * κ * F' x / (x + κ) ≤ ε * F' x := by
        rw [div_le_iff₀ hR]; nlinarith [mul_nonneg (mul_nonneg hε.le hF'0) hxpos.le]
      have hc : p x / (x + κ) ≤ A / (x + κ) ^ 2 := by
        rw [sq, ← div_div]; exact div_le_div_of_nonneg_right hpA' hR.le
      calc |p' x| = |ε * κ * F' x - p x| / (x + κ) := by
            simp only [hp'def]; rw [abs_div, abs_of_pos hR]
        _ ≤ (ε * κ * F' x + p x) / (x + κ) := div_le_div_of_nonneg_right ha hR.le
        _ = ε * κ * F' x / (x + κ) + p x / (x + κ) := add_div _ _ _
        _ ≤ ε * F' x + A / (x + κ) ^ 2 := add_le_add hb hc
    -- `|p''| ≤ ε|F''| + (2/κ)|p'|`
    have h2 : |p'' x| ≤ ε * |F'' x| + 2 / κ * |p' x| := by
      have ha : |ε * κ * F'' x - 2 * p' x| ≤ ε * κ * |F'' x| + 2 * |p' x| := by
        calc |ε * κ * F'' x - 2 * p' x| ≤ |ε * κ * F'' x| + |2 * p' x| := abs_sub _ _
          _ = ε * κ * |F'' x| + 2 * |p' x| := by
            rw [abs_mul (ε * κ) (F'' x), abs_mul 2 (p' x), abs_of_pos hεκ, abs_two]
      calc |p'' x| = |ε * κ * F'' x - 2 * p' x| / (x + κ) := by
            simp only [hp''def]; rw [abs_div, abs_of_pos hR]
        _ ≤ (ε * κ * |F'' x| + 2 * |p' x|) / (x + κ) := div_le_div_of_nonneg_right ha hR.le
        _ = ε * |F'' x| * (κ / (x + κ)) + 2 * |p' x| / (x + κ) := by field_simp
        _ ≤ ε * |F'' x| * 1 + 2 * |p' x| / κ := by
            gcongr
            · exact (div_le_one hR).mpr hκR
        _ = ε * |F'' x| + 2 / κ * |p' x| := by ring
    have h3 : |Q' x| ≤ (|p' x| + |p'' x|) / 2 := by
      have : |p x * p' x| ≤ |p' x| := by
        rw [abs_mul, abs_of_nonneg hp]
        calc p x * |p' x| ≤ 1 * |p' x| := by gcongr
          _ = |p' x| := one_mul _
      simp only [hQ'def]
      calc |-(p x * p' x) / 2 - p'' x / 2| ≤ |-(p x * p' x) / 2| + |p'' x / 2| := abs_sub _ _
        _ = |p x * p' x| / 2 + |p'' x| / 2 := by
            rw [abs_div, abs_div, abs_neg, abs_two]
        _ ≤ (|p' x| + |p'' x|) / 2 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 + 2 / κ by positivity)
    have h5 : 0 ≤ |p' x| := abs_nonneg _
    have h6 : 0 ≤ 2 / κ * |p' x| := by positivity
    have h7 : 0 ≤ ε * |F'' x| := mul_nonneg hε.le (abs_nonneg _)
    have h8 : (1 + 2 / κ) * |p' x| = |p' x| + 2 / κ * |p' x| := by ring
    simp only [hgdef]
    linarith
  -- a primitive `G` of `g` with bounded increments
  have hcF : ContinuousOn F'' (Ici ξ₀) := hF.cont2.mono fun t ht => hin t ht
  set f2e : ℝ → ℝ := fun t => |F'' (max t ξ₀)| with hf2e
  have hf2ec : Continuous f2e :=
    (continuous_abs.comp_continuousOn hcF).comp_continuous (continuous_id.max continuous_const)
      (fun t => mem_Ici.mpr (le_max_right _ _))
  set I2 : ℝ → ℝ := fun x => ∫ t in ξ₀..x, f2e t with hI2
  set G : ℝ → ℝ := fun x => (1 + 2 / κ) * (ε * F x - A / (x + κ)) + ε * I2 x with hGdef
  have hGd : ∀ x, ξ₀ ≤ x → HasDerivAt G (g x) x := fun x hx => by
    have hR := (hRpos x (hin x hx)).ne'
    have h1 := (((hF.hasDeriv x (hin x hx)).const_mul ε).fun_sub
      ((hasDerivAt_const x A).div ((hasDerivAt_id x).add_const κ) hR)).const_mul (1 + 2 / κ)
    have h2 := ((hf2ec.integral_hasStrictDerivAt ξ₀ x).hasDerivAt).const_mul ε
    refine (h1.fun_add h2).congr_deriv ?_
    simp only [hgdef, hf2e, max_eq_left hx, id]
    field_simp
    ring
  have hiF : IntegrableOn (fun t => |F'' t|) (Ioi 0) := hF.integrable2.abs
  set M2 := ∫ t in Ioi (0:ℝ), |F'' t| with hM2
  have hI2le : ∀ x, ξ₀ ≤ x → I2 x ≤ M2 := fun x hx => by
    have e : I2 x = ∫ t in ξ₀..x, |F'' t| := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hx] at ht
      simp only [hf2e, max_eq_left ht.1]
    rw [e, intervalIntegral.integral_of_le hx]
    refine setIntegral_mono_set hiF ?_ ?_
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => abs_nonneg _
    · exact Eventually.of_forall fun t ht => mem_Ioi.mpr (by linarith [ht.1])
  set M := (1 + 2 / κ) * (ε * (Finf - F ξ₀) + A / (ξ₀ + κ)) + ε * M2 with hMdef
  have hGM : ∀ x, ξ₀ ≤ x → G x - G ξ₀ ≤ M := fun x hx => by
    have h1 := hF.le_Finf (show 0 ≤ x by linarith)
    have h2 := hI2le x hx
    have h3 : 0 ≤ A / (x + κ) := div_nonneg (by linarith) (by linarith)
    have hI0 : I2 ξ₀ = 0 := by simp [hI2]
    simp only [hGdef, hMdef, hI0]
    have := mul_le_mul_of_nonneg_left (show ε * F x - A / (x + κ) - (ε * F ξ₀ - A / (ξ₀ + κ)) ≤
      ε * (Finf - F ξ₀) + A / (ξ₀ + κ) by nlinarith) (show (0:ℝ) ≤ 1 + 2 / κ by positivity)
    nlinarith
  -- Liouville transform and energy
  obtain ⟨-, hΨd⟩ := psi_props (ε := ε) hF.cont hκ
  set Ψ := Psi F ε κ with hΨdef
  set w : ℝ → ℝ := fun x => exp (Ψ x) * H x with hwdef
  set w' : ℝ → ℝ := fun x => exp (Ψ x) * (H' x + p x * H x / 2) with hw'def
  have hwd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt w (w' x) x := fun x hx => by
    have h := ((hΨd x hx).exp).fun_mul (hH x hx)
    refine h.congr_deriv ?_
    simp only [hw'def, hpdef]; ring
  have hw'd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt w' (-Q x * w x) x := fun x hx => by
    have h1 := (hH' x hx).fun_add (((hpd x hx).fun_mul (hH x hx)).div_const 2)
    have h := ((hΨd x hx).exp).fun_mul h1
    refine h.congr_deriv ?_
    have hH'' : H'' x = -(p x * H' x) - q * H x := by
      have := hode x hx
      simp only [hpdef]
      linarith
    rw [hH'']
    simp only [hQdef, hwdef, hpdef]
    ring
  set 𝓕 : ℝ → ℝ := fun x => w' x * w' x + Q x * (w x * w x) with h𝓕def
  have h𝓕d : ∀ x ∈ Ioi (0:ℝ), HasDerivAt 𝓕 (Q' x * (w x * w x)) x := fun x hx => by
    have h := ((hw'd x hx).fun_mul (hw'd x hx)).fun_add
      ((hQd x hx).fun_mul ((hwd x hx).fun_mul (hwd x hx)))
    refine h.congr_deriv ?_
    ring
  have hww : ∀ x, ξ₀ ≤ x → w x * w x ≤ 2 / q * 𝓕 x := fun x hx => by
    have := (hQb x hx).1
    have h1 : q / 2 * (w x * w x) ≤ 𝓕 x := by
      simp only [h𝓕def]; nlinarith [mul_self_nonneg (w' x), mul_self_nonneg (w x)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]; nlinarith
  have h𝓕0 : ∀ x, ξ₀ ≤ x → 0 ≤ 𝓕 x := fun x hx => by
    have := (hQb x hx).1
    simp only [h𝓕def]; nlinarith [mul_self_nonneg (w' x), mul_self_nonneg (w x)]
  have hg0 : ∀ x, ξ₀ ≤ x → 0 ≤ g x := fun x hx => (abs_nonneg _).trans (hQ'g x hx)
  set c := 2 / q with hcdef
  have hdec : MonotoneOn (fun x => -(𝓕 x * exp (-(c * G x)))) (Ici ξ₀) := by
    refine monotoneOn_Ici_of_hasDerivAt
      (g' := fun x => -(Q' x * (w x * w x) * exp (-(c * G x)) +
        𝓕 x * (exp (-(c * G x)) * -(c * g x))))
      (fun x hx => (((h𝓕d x (hin x hx)).fun_mul
        (((hGd x hx).const_mul c).fun_neg.exp)).fun_neg).continuousAt.continuousWithinAt)
      (fun x hx => ((h𝓕d x (hin x (le_of_lt hx))).fun_mul
        (((hGd x (le_of_lt hx)).const_mul c).fun_neg.exp)).fun_neg)
      (fun x hx => ?_)
    have hx' := le_of_lt (mem_Ioi.mp hx)
    have h1 : Q' x * (w x * w x) ≤ g x * (w x * w x) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hQ'g x hx')) (mul_self_nonneg _)
    have h2 : g x * (w x * w x) ≤ g x * (c * 𝓕 x) := mul_le_mul_of_nonneg_left (hww x hx') (hg0 x hx')
    have he := exp_pos (-(c * G x))
    have e : -(Q' x * (w x * w x) * exp (-(c * G x)) + 𝓕 x * (exp (-(c * G x)) * -(c * g x))) =
        (g x * (c * 𝓕 x) - Q' x * (w x * w x)) * exp (-(c * G x)) := by ring
    rw [e]
    exact mul_nonneg (by linarith) he.le
  have hinc : MonotoneOn (fun x => 𝓕 x * exp (c * G x)) (Ici ξ₀) := by
    refine monotoneOn_Ici_of_hasDerivAt
      (g' := fun x => Q' x * (w x * w x) * exp (c * G x) + 𝓕 x * (exp (c * G x) * (c * g x)))
      (fun x hx => ((h𝓕d x (hin x hx)).fun_mul
        (((hGd x hx).const_mul c).exp)).continuousAt.continuousWithinAt)
      (fun x hx => (h𝓕d x (hin x (le_of_lt hx))).fun_mul (((hGd x (le_of_lt hx)).const_mul c).exp))
      (fun x hx => ?_)
    have hx' := le_of_lt (mem_Ioi.mp hx)
    have h0 : -g x ≤ Q' x := by linarith [neg_abs_le (Q' x), hQ'g x hx']
    have h1 : -g x * (w x * w x) ≤ Q' x * (w x * w x) :=
      mul_le_mul_of_nonneg_right h0 (mul_self_nonneg _)
    have h2 : g x * (w x * w x) ≤ g x * (c * 𝓕 x) := mul_le_mul_of_nonneg_left (hww x hx') (hg0 x hx')
    have he := exp_pos (c * G x)
    have e : Q' x * (w x * w x) * exp (c * G x) + 𝓕 x * (exp (c * G x) * (c * g x)) =
        (Q' x * (w x * w x) + g x * (c * 𝓕 x)) * exp (c * G x) := by ring
    rw [e]
    exact mul_nonneg (by linarith) he.le
  have hc0 : 0 ≤ c := by positivity
  have h𝓕up : ∀ x, ξ₀ ≤ x → 𝓕 x ≤ 𝓕 ξ₀ * exp (c * M) := fun x hx => by
    have h := hdec (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    simp only [neg_le_neg_iff] at h
    have h' : 𝓕 x ≤ 𝓕 ξ₀ * exp (c * (G x - G ξ₀)) := by
      have := mul_le_mul_of_nonneg_right h (exp_pos (c * G x)).le
      rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, mul_assoc, ← exp_add] at this
      convert this using 3; ring
    calc 𝓕 x ≤ 𝓕 ξ₀ * exp (c * (G x - G ξ₀)) := h'
      _ ≤ 𝓕 ξ₀ * exp (c * M) := by
        gcongr
        · exact h𝓕0 ξ₀ le_rfl
        · exact hGM x hx
  have h𝓕low : ∀ x, ξ₀ ≤ x → 𝓕 ξ₀ * exp (-(c * M)) ≤ 𝓕 x := fun x hx => by
    have h := hinc (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    have h' : 𝓕 ξ₀ * exp (-(c * (G x - G ξ₀))) ≤ 𝓕 x := by
      have := mul_le_mul_of_nonneg_right h (exp_pos (-(c * G x))).le
      rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add, add_neg_cancel, exp_zero, mul_one] at this
      convert this using 3; ring
    calc 𝓕 ξ₀ * exp (-(c * M)) ≤ 𝓕 ξ₀ * exp (-(c * (G x - G ξ₀))) := by
          gcongr
          · exact h𝓕0 ξ₀ le_rfl
          · exact hGM x hx
      _ ≤ 𝓕 x := h'
  -- relate `H² + H'²/q` to the energy
  have hHw : ∀ x, H x = exp (-Ψ x) * w x := fun x => by
    simp only [hwdef]; rw [← mul_assoc, ← exp_add]; simp
  have hH'w : ∀ x, H' x = exp (-Ψ x) * (w' x - p x * w x / 2) := fun x => by
    simp only [hwdef, hw'def]
    rw [show exp (Ψ x) * (H' x + p x * H x / 2) - p x * (exp (Ψ x) * H x) / 2 =
      exp (Ψ x) * H' x by ring, ← mul_assoc, ← exp_add]
    simp
  set T : ℝ → ℝ := fun x => w x * w x + (w' x - p x * w x / 2) ^ 2 / q with hTdef
  have hST : ∀ x, √(H x ^ 2 + H' x ^ 2 / q) = exp (-Ψ x) * √(T x) := fun x => by
    have : H x ^ 2 + H' x ^ 2 / q = exp (-Ψ x) ^ 2 * T x := by
      rw [hHw x, hH'w x]; simp only [hTdef]; ring
    rw [this, sqrt_mul (sq_nonneg _), sqrt_sq (exp_pos _).le]
  have hTup : ∀ x, ξ₀ ≤ x → T x ≤ 3 / q * 𝓕 x := fun x hx => by
    obtain ⟨hQ1, -⟩ := hQb x hx
    have h0 := hp0 x (hin x hx)
    have hpq : p x * p x ≤ 1 * q := by
      have h1 := (hpt x hx).1
      exact mul_le_mul (h1.le.trans (min_le_left _ _)) (h1.le.trans (min_le_right _ _)) h0
        zero_le_one
    have e1 : (w' x - p x * w x / 2) ^ 2 =
        2 * (w' x * w' x) + p x * p x * (w x * w x) / 2 - (w' x + p x * w x / 2) ^ 2 := by ring
    have e2 : p x * p x * (w x * w x) ≤ 1 * q * (w x * w x) :=
      mul_le_mul_of_nonneg_right hpq (mul_self_nonneg _)
    have hsq : (w' x - p x * w x / 2) ^ 2 ≤ 2 * (w' x * w' x) + q / 2 * (w x * w x) := by
      rw [e1]; linarith [sq_nonneg (w' x + p x * w x / 2)]
    have h4 : (w' x - p x * w x / 2) ^ 2 / q ≤ (2 * (w' x * w' x) + q / 2 * (w x * w x)) / q :=
      div_le_div_of_nonneg_right hsq hq.le
    have h5 : (2 * (w' x * w' x) + q / 2 * (w x * w x)) / q =
        2 * (w' x * w' x / q) + w x * w x / 2 := by field_simp
    have h6 : 3 / q * 𝓕 x = 3 * (w' x * w' x / q) + 3 * (Q x * (w x * w x)) / q := by
      simp only [h𝓕def]; field_simp
    have h7 : 3 / 2 * (w x * w x) ≤ 3 * (Q x * (w x * w x)) / q := by
      rw [le_div_iff₀ hq]
      nlinarith [mul_le_mul_of_nonneg_right hQ1 (mul_self_nonneg (w x))]
    have hA1 : 0 ≤ w' x * w' x / q := div_nonneg (mul_self_nonneg _) hq.le
    simp only [hTdef]
    linarith [mul_self_nonneg (w x)]
  have hTlow : ∀ x, ξ₀ ≤ x → 𝓕 x / (4 * q) ≤ T x := fun x hx => by
    obtain ⟨-, hQ2⟩ := hQb x hx
    have h0 := hp0 x (hin x hx)
    have hpq : p x * p x ≤ 1 * q := by
      have h1 := (hpt x hx).1
      exact mul_le_mul (h1.le.trans (min_le_left _ _)) (h1.le.trans (min_le_right _ _)) h0
        zero_le_one
    have e1 : (w' x - p x * w x / 2) ^ 2 =
        w' x * w' x / 2 - p x * p x * (w x * w x) / 4 + (w' x - p x * w x) ^ 2 / 2 := by ring
    have e2 : p x * p x * (w x * w x) ≤ 1 * q * (w x * w x) :=
      mul_le_mul_of_nonneg_right hpq (mul_self_nonneg _)
    have hsq : w' x * w' x / 2 - q / 4 * (w x * w x) ≤ (w' x - p x * w x / 2) ^ 2 := by
      rw [e1]; linarith [sq_nonneg (w' x - p x * w x)]
    have h4 : (w' x * w' x / 2 - q / 4 * (w x * w x)) / q ≤ (w' x - p x * w x / 2) ^ 2 / q :=
      div_le_div_of_nonneg_right hsq hq.le
    have h5 : (w' x * w' x / 2 - q / 4 * (w x * w x)) / q =
        (w' x * w' x / q) / 2 - (w x * w x) / 4 := by field_simp
    have h9a : 𝓕 x / (4 * q) = (w' x * w' x / q) / 4 + Q x * (w x * w x) / (4 * q) := by
      simp only [h𝓕def]; field_simp
    have h9b : Q x * (w x * w x) / (4 * q) ≤ w x * w x / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hQ2 (mul_self_nonneg (w x))]
    have hA1 : 0 ≤ w' x * w' x / q := div_nonneg (mul_self_nonneg _) hq.le
    simp only [hTdef]
    linarith [mul_self_nonneg (w x)]
  -- conclusion
  refine ⟨ξ₀, by linarith, √(3 / q * (𝓕 ξ₀ * exp (c * M))) + 1, by positivity, ?_, ?_⟩
  · intro x hx
    rw [hST x, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    calc √(T x) ≤ √(3 / q * (𝓕 ξ₀ * exp (c * M))) := by
          apply sqrt_le_sqrt
          calc T x ≤ 3 / q * 𝓕 x := hTup x hx
            _ ≤ 3 / q * (𝓕 ξ₀ * exp (c * M)) := by gcongr; exact h𝓕up x hx
      _ ≤ √(3 / q * (𝓕 ξ₀ * exp (c * M))) + 1 := by linarith
  · rintro ⟨x₁, hx₁, hHx₁⟩
    -- the energy at `ξ₀` is positive for a nontrivial solution
    have h𝓕pos : 0 < 𝓕 ξ₀ := by
      rcases (h𝓕0 ξ₀ le_rfl).lt_or_eq with h | h
      · exact h
      · exfalso
        have hQ1 := (hQb ξ₀ le_rfl).1
        have hw0 : w ξ₀ = 0 := by
          have : w ξ₀ * w ξ₀ = 0 := by
            have := hww ξ₀ le_rfl; rw [← h, mul_zero] at this
            nlinarith [mul_self_nonneg (w ξ₀)]
          exact mul_self_eq_zero.mp this
        have hw'0 : w' ξ₀ = 0 := by
          have : w' ξ₀ * w' ξ₀ = 0 := by
            simp only [h𝓕def] at h; rw [hw0] at h; linarith [mul_self_nonneg (w' ξ₀)]
          exact mul_self_eq_zero.mp this
        have hH0 : H ξ₀ = 0 := by rw [hHw ξ₀, hw0, mul_zero]
        have hH'0 : H' ξ₀ = 0 := by rw [hH'w ξ₀, hw0, hw'0]; ring
        have hzero := eq_zero_of_zero_at (p := p) (P := A / κ)
          (fun x hx => by
            rw [abs_of_nonneg (hp0 x hx)]
            exact (hpA x hx).trans (div_le_div_of_nonneg_left (by linarith) hκ
              (by linarith [mem_Ioi.mp hx])))
          hH hH' (fun x hx => hode x hx) (hin ξ₀ le_rfl) hH0 hH'0
        exact hHx₁ (hzero x₁ hx₁)
    refine ⟨√(𝓕 ξ₀ * exp (-(c * M)) / (4 * q)), by positivity, fun x hx => ?_⟩
    rw [hST x, mul_comm (exp (-Ψ x))]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    apply sqrt_le_sqrt
    calc 𝓕 ξ₀ * exp (-(c * M)) / (4 * q) ≤ 𝓕 x / (4 * q) :=
          div_le_div_of_nonneg_right (h𝓕low x hx) (by positivity)
      _ ≤ T x := hTlow x hx

/-- **Proposition 2(b), bound on the envelope.** `e^{-Ψ(ξ)} ≤ (κ/R)^{a₀/2}`, `a₀ = 1 + εκF(0)`. -/
theorem prop2b_psi_bound (hF : SheetFlow F F' F'' Finf) {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    ∀ x, 0 ≤ x → exp (-Psi F ε κ x) ≤ (κ / (x + κ)) ^ ((1 + ε * κ * F 0) / 2) := by
  obtain ⟨hΨc, hΨd⟩ := psi_props (ε := ε) hF.cont hκ
  set a₀ := 1 + ε * κ * F 0
  have hlogd : ∀ x ∈ Ioi (-κ), HasDerivAt (fun x => log ((x + κ) / κ)) (1 / (x + κ)) x := by
    intro x hx
    have hR : 0 < x + κ := by have := mem_Ioi.mp hx; linarith
    have h := (((hasDerivAt_id x).add_const κ).div_const κ).log (div_pos hR hκ).ne'
    refine h.congr_deriv ?_
    simp only [id]; field_simp
  have hmono : MonotoneOn (fun x => Psi F ε κ x - a₀ / 2 * log ((x + κ) / κ)) (Ici 0) := by
    refine monotoneOn_Ici_of_hasDerivAt
      (g' := fun x => (1 + ε * κ * F x) / (x + κ) / 2 - a₀ / 2 * (1 / (x + κ)))
      (fun x hx => (hΨc x hx).sub (((hlogd x (mem_Ioi.mpr (by linarith [mem_Ici.mp hx]))
        ).continuousAt.continuousWithinAt).const_mul _))
      (fun x hx => (hΨd x hx).fun_sub ((hlogd x (mem_Ioi.mpr (by linarith [mem_Ioi.mp hx]))
        ).const_mul _))
      (fun x hx => ?_)
    have hx0 := mem_Ioi.mp hx
    have hR : 0 < x + κ := by linarith
    have hF0 := hF.ge_F0 hx0.le
    have : a₀ ≤ 1 + ε * κ * F x := by
      simp only [a₀]; nlinarith [mul_pos hε hκ]
    rw [sub_nonneg, div_div, mul_one_div, div_div, mul_comm (x + κ) 2]
    exact div_le_div_of_nonneg_right this (by positivity)
  intro x hx
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [Psi_zero, zero_add, div_self hκ.ne', log_one, mul_zero, sub_zero] at h
  have hR : 0 < x + κ := by linarith
  rw [rpow_def_of_pos (div_pos hκ hR)]
  apply exp_le_exp.mpr
  rw [log_div hκ.ne' hR.ne']
  rw [log_div hR.ne' hκ.ne'] at h
  linarith

/-- **Proposition 2(b), algebraic decay.** If moreover `F∞ - F = O(R^{-γ})` with `γ > 0`, then
`e^{-Ψ} ≍ R^{-a∞/2}` with `a∞ = 1 + εκF∞`. -/
theorem prop2b_algebraic (hF : SheetFlow F F' F'' Finf) {ε κ γ : ℝ} (hε : 0 < ε) (hκ : 0 < κ)
    (hγ : 0 < γ) (hO : (fun x => Finf - F x) =O[atTop] fun x => (x + κ) ^ (-γ)) :
    (fun x => exp (-Psi F ε κ x)) =Θ[atTop] fun x => (x + κ) ^ (-((1 + ε * κ * Finf) / 2)) := by
  obtain ⟨hΨc, hΨd⟩ := psi_props (ε := ε) hF.cont hκ
  have hεκ : 0 < ε * κ := mul_pos hε hκ
  set a := 1 + ε * κ * Finf with ha
  have hlogd : ∀ x ∈ Ioi (-κ), HasDerivAt (fun x => log ((x + κ) / κ)) (1 / (x + κ)) x := by
    intro x hx
    have hR : 0 < x + κ := by have := mem_Ioi.mp hx; linarith
    have h := (((hasDerivAt_id x).add_const κ).div_const κ).log (div_pos hR hκ).ne'
    refine h.congr_deriv ?_
    simp only [id]; field_simp
  set D : ℝ → ℝ := fun x => Psi F ε κ x - a / 2 * log ((x + κ) / κ) with hD
  -- `D ≤ 0` (since `F ≤ F∞`)
  have hanti : MonotoneOn (fun x => -D x) (Ici 0) := by
    refine monotoneOn_Ici_of_hasDerivAt
      (g' := fun x => -((1 + ε * κ * F x) / (x + κ) / 2 - a / 2 * (1 / (x + κ))))
      (fun x hx => ((hΨc x hx).sub (((hlogd x (mem_Ioi.mpr (by linarith [mem_Ici.mp hx]))
        ).continuousAt.continuousWithinAt).const_mul _)).neg)
      (fun x hx => ((hΨd x hx).fun_sub ((hlogd x (mem_Ioi.mpr (by linarith [mem_Ioi.mp hx]))
        ).const_mul _)).fun_neg)
      (fun x hx => ?_)
    have hx0 := mem_Ioi.mp hx
    have hR : 0 < x + κ := by linarith
    have hFl := hF.le_Finf hx0.le
    have : 1 + ε * κ * F x ≤ a := by simp only [ha]; nlinarith
    rw [neg_nonneg, sub_nonpos, div_div, mul_one_div, div_div, mul_comm (x + κ) 2]
    exact div_le_div_of_nonneg_right this (by positivity)
  have hD0 : ∀ x, 0 ≤ x → D x ≤ 0 := fun x hx => by
    have := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    simp only [hD, Psi_zero, zero_add, div_self hκ.ne', log_one, mul_zero, sub_zero] at this
    simp only [hD]; linarith
  -- lower bound for `D` from `F∞ - F ≤ C R^{-γ}`
  obtain ⟨C, hCpos, hC⟩ := hO.exists_pos
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hC.bound
  set X := max X₁ 1 with hXdef
  have hX1 : 1 ≤ X := le_max_right _ _
  have hdiff : ∀ x, X ≤ x → Finf - F x ≤ C * (x + κ) ^ (-γ) := fun x hx => by
    have h := hX₁ x ((le_max_left _ _).trans hx)
    have hR : 0 < x + κ := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hR _)] at h
    exact (le_abs_self _).trans h
  set E : ℝ → ℝ := fun x => D x - ε * κ * C / (2 * γ) * (x + κ) ^ (-γ) with hE
  have hrpd : ∀ x ∈ Ioi (-κ), HasDerivAt (fun x => (x + κ) ^ (-γ))
      (1 * (-γ) * (x + κ) ^ (-γ - 1)) x := fun x hx => by
    have hR : 0 < x + κ := by have := mem_Ioi.mp hx; linarith
    exact ((hasDerivAt_id x).add_const κ).rpow_const (Or.inl hR.ne')
  have hEmono : MonotoneOn E (Ici X) := by
    refine monotoneOn_Ici_of_hasDerivAt
      (g' := fun x => ((1 + ε * κ * F x) / (x + κ) / 2 - a / 2 * (1 / (x + κ))) -
        ε * κ * C / (2 * γ) * (1 * (-γ) * (x + κ) ^ (-γ - 1)))
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · have hx0 : x ∈ Ioi (0:ℝ) := mem_Ioi.mpr (by linarith [mem_Ici.mp hx])
      have hxk : x ∈ Ioi (-κ) := mem_Ioi.mpr (by linarith [mem_Ioi.mp hx0])
      exact (((hΨd x hx0).fun_sub ((hlogd x hxk).const_mul _)).fun_sub
        ((hrpd x hxk).const_mul _)).continuousAt.continuousWithinAt
    · have hx0 : x ∈ Ioi (0:ℝ) := mem_Ioi.mpr (by linarith [mem_Ioi.mp hx])
      have hxk : x ∈ Ioi (-κ) := mem_Ioi.mpr (by linarith [mem_Ioi.mp hx0])
      exact ((hΨd x hx0).fun_sub ((hlogd x hxk).const_mul _)).fun_sub ((hrpd x hxk).const_mul _)
    · have hxX := le_of_lt (mem_Ioi.mp hx)
      have hR : 0 < x + κ := by linarith
      have hd := hdiff x hxX
      have hr : (x + κ) ^ (-γ - 1) = (x + κ) ^ (-γ) / (x + κ) := rpow_sub_one hR.ne' _
      rw [hr]
      have hrp : 0 < (x + κ) ^ (-γ) := rpow_pos_of_pos hR _
      have e : (1 + ε * κ * F x) / (x + κ) / 2 - a / 2 * (1 / (x + κ)) -
          ε * κ * C / (2 * γ) * (1 * (-γ) * ((x + κ) ^ (-γ) / (x + κ))) =
          ε * κ * (C * (x + κ) ^ (-γ) - (Finf - F x)) / (2 * (x + κ)) := by
        simp only [ha]; field_simp; ring
      rw [e]
      exact div_nonneg (mul_nonneg hεκ.le (by linarith)) (by positivity)
  have hDlow : ∀ x, X ≤ x → E X ≤ D x := fun x hx => by
    have h := hEmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    have hR : 0 < x + κ := by linarith
    have : 0 ≤ ε * κ * C / (2 * γ) * (x + κ) ^ (-γ) := by
      have := rpow_pos_of_pos hR (-γ); positivity
    simp only [hE] at h
    linarith
  -- `e^{-Ψ} = e^{-D} κ^{a/2} R^{-a/2}`
  have hrep : ∀ x, 0 ≤ x → exp (-Psi F ε κ x) =
      exp (-D x) * κ ^ (a / 2) * (x + κ) ^ (-(a / 2)) := fun x hx => by
    have hR : 0 < x + κ := by linarith
    rw [rpow_def_of_pos hκ, rpow_def_of_pos hR, ← exp_add, ← exp_add]
    congr 1
    simp only [hD]
    rw [log_div hR.ne' hκ.ne']
    ring
  have hka : 0 < κ ^ (a / 2) := rpow_pos_of_pos hκ _
  refine ⟨IsBigO.of_bound (exp (-E X) * κ ^ (a / 2)) ?_,
    IsBigO.of_bound (κ ^ (a / 2))⁻¹ ?_⟩
  · filter_upwards [eventually_ge_atTop X] with x hx
    have hx0 : 0 ≤ x := by linarith
    have hR : 0 < x + κ := by linarith
    have hrp := rpow_pos_of_pos hR (-(a / 2))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), abs_of_pos hrp, hrep x hx0]
    have : exp (-D x) ≤ exp (-E X) := exp_le_exp.mpr (by linarith [hDlow x hx])
    have := mul_le_mul_of_nonneg_right this (mul_pos hka hrp).le
    nlinarith
  · filter_upwards [eventually_ge_atTop X] with x hx
    have hx0 : 0 ≤ x := by linarith
    have hR : 0 < x + κ := by linarith
    have hrp := rpow_pos_of_pos hR (-(a / 2))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), abs_of_pos hrp, hrep x hx0]
    have h1 : 1 ≤ exp (-D x) := one_le_exp (by linarith [hD0 x hx0])
    rw [show (κ ^ (a / 2))⁻¹ * (exp (-D x) * κ ^ (a / 2) * (x + κ) ^ (-(a / 2))) =
      exp (-D x) * (x + κ) ^ (-(a / 2)) by field_simp]
    nlinarith

/-- **Proposition 2(b), decay.** Every solution tends to zero (so `H(∞) = 0` imposes nothing). -/
theorem prop2b_tendsto (hF : SheetFlow F F' F'' Finf) {ε κ q : ℝ} (hε : 0 < ε) (hκ : 0 < κ)
    (hq : 0 < q) {H H' H'' : ℝ → ℝ}
    (hH : ∀ x ∈ Ioi (0:ℝ), HasDerivAt H (H' x) x)
    (hH' : ∀ x ∈ Ioi (0:ℝ), HasDerivAt H' (H'' x) x)
    (hode : ∀ x ∈ Ioi (0:ℝ), H'' x + (1 + ε * κ * F x) / (x + κ) * H' x + q * H x = 0) :
    Tendsto H atTop (𝓝 0) := by
  obtain ⟨ξ₀, hξ₀, c₂, hc₂, hup, -⟩ := prop2b_envelope hF hε hκ hq hH hH' hode
  set a₀ := 1 + ε * κ * F 0
  have ha₀ : 0 < a₀ / 2 := by
    have := mul_nonneg (mul_pos hε hκ).le hF.nonneg; simp only [a₀]; linarith
  have hlim : Tendsto (fun x => c₂ * (κ / (x + κ)) ^ (a₀ / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => κ / (x + κ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ κ tendsto_id)
    have h2 := ((continuousAt_rpow_const 0 (a₀ / 2) (Or.inr ha₀.le)).tendsto.comp h1)
    rw [zero_rpow ha₀.ne'] at h2
    simpa using h2.const_mul c₂
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop ξ₀] with x hx
  rw [Real.norm_eq_abs]
  calc |H x| = √(H x ^ 2) := (sqrt_sq_eq_abs _).symm
    _ ≤ √(H x ^ 2 + H' x ^ 2 / q) := sqrt_le_sqrt (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hq.le))
    _ ≤ c₂ * exp (-Psi F ε κ x) := hup x hx
    _ ≤ c₂ * (κ / (x + κ)) ^ (a₀ / 2) :=
        mul_le_mul_of_nonneg_left (prop2b_psi_bound hF hε hκ x (by linarith)) hc₂.le

end Nanofluid.Modes
