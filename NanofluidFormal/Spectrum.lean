/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import NanofluidFormal.GroundStateExistence
public import Upstream.Mathlib.Analysis.ODE.SturmPicone

/-!
# Prop. 4: the Dirichlet spectrum is discrete, for a general drift

Prop. 4 asserts that `T` has purely discrete, simple spectrum `q₁ < q₂ < ⋯`. The paper deduces this
from a compact embedding. Here the ordering and discreteness of the eigenvalues are proved by
Sturm oscillation theory, without operator theory.

* `zero_count_bound`: for every `M` there is `N` such that every nontrivial solution with `μ ≤ M`
  has at most `N` zeros in `(0, ∞)`. On `[X, ∞)`, where `εF ≥ 1 + εM`, the positive function
  `e^{-ξ}` solves a comparison equation with a larger potential, so there is at most one zero. On
  `[0, X]` Sturm–Picone comparison with `sin` keeps the zeros `π/m` apart.
* `zeros_card_lt` (**oscillation**): if `μ < μ'` are eigenvalues, the eigenfunction for `μ'` has
  strictly more zeros than the one for `μ`. On each gap between consecutive zeros the Sturm
  comparison theorem applies. On the last, unbounded gap the Wronskian argument applies, since
  `W → 0` for fast solutions.
* `eigen_finite_below`, `prop4_discrete` (**Prop. 4, discreteness**): for every `M` only finitely
  many eigenvalues satisfy `μ ≤ M`. The least one is `μ₁`, with a positive eigenfunction, and all
  eigenvalues are simple. So the eigenvalues form an increasing sequence without finite
  accumulation points.
-/

@[expose] public section

open Filter Topology Set Real Asymptotics

namespace Nanofluid.Spectrum

open Nanofluid.SlowMode Nanofluid.SelectedGeneral Nanofluid.Spectral
open Nanofluid.GroundStateExistence ODE

variable {F F' : ℝ → ℝ} {δ ε : ℝ}

/-- The zeros of `y` in `(0, ∞)`. -/
def zeros (y : ℝ → ℝ) : Set ℝ := {t | 0 < t ∧ y t = 0}

lemma Drift.tendsto_atTop (hF : Drift F F' δ) : Tendsto F atTop atTop := by
  obtain ⟨C, hC⟩ := hF.rem.bound
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (δ - |C|) tendsto_id)
  filter_upwards [hC, eventually_ge_atTop 1] with ξ h1 h2
  have hξ : (0:ℝ) < ξ := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hξ] at h1
  have h3 : C * ξ⁻¹ ≤ |C| := by
    have hi : ξ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
    have hi0 : 0 ≤ ξ⁻¹ := inv_nonneg.mpr hξ.le
    nlinarith [le_abs_self C, abs_nonneg C, neg_abs_le C]
  have := (abs_le.mp (h1.trans h3)).1
  simp only [id]; linarith

/-- A solution with `y'(0) ≠ 0` does not vanish identically on any interval. -/
lemma IsSol.exists_ne (hFc : ContinuousOn F (Ici 0)) {μ : ℝ} {y y' : ℝ → ℝ}
    (hy : IsSol F ε μ y y') (hn : y' 0 ≠ 0) {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) :
    ∃ t ∈ Icc c d, y t ≠ 0 := by
  by_contra h
  push Not at h
  have ht₁ : (c + d) / 2 ∈ Ioo c d := ⟨by linarith, by linarith⟩
  have hd1 := (hy.hasDerivAt (by linarith [ht₁.1] : 0 < (c + d) / 2)).1
  have hz : y =ᶠ[𝓝 ((c + d) / 2)] fun _ => 0 := by
    filter_upwards [Icc_mem_nhds ht₁.1 ht₁.2] with t ht using h t ht
  have h0 : y' ((c + d) / 2) = 0 :=
    hd1.unique ((hasDerivAt_const ((c + d) / 2) (0:ℝ)).congr_of_eventuallyEq hz)
  have hsol := hy.toSturm hFc d
  have hρc : ContinuousOn (rho F ε) (Icc 0 d) := (continuous_rho hFc).continuousOn
  have hz' := hsol.eq_zero_of_eq_zero (fun t _ => (exp_pos _).ne') hρc
    (continuousOn_const.mul hρc) ⟨by linarith [ht₁.1], ht₁.2.le⟩
    (h _ (Ioo_subset_Icc_self ht₁)) (by rw [h0, mul_zero]) 0 ⟨le_rfl, by linarith⟩
  have := hz'.2
  rcases mul_eq_zero.mp this with h' | h'
  · exact (exp_pos _).ne' h'
  · exact hn h'

/-- **No two zeros in the far field.** If `εμ + 1 ≤ εF` on `[X, ∞)`, a solution with
`y'(0) ≠ 0` has at most one zero in `[X, ∞)`. The comparison function is `e^{-ξ}`, a positive
solution of `(ρv')' + ρ(εF - 1)v = 0`. -/
lemma zeros_tail_subsingleton (hFc : ContinuousOn F (Ici 0)) {μ X : ℝ} (hX : 0 ≤ X)
    (hXF : ∀ ξ, X ≤ ξ → ε * μ + 1 ≤ ε * F ξ) {y y' : ℝ → ℝ} (hy : IsSol F ε μ y y')
    (hn : y' 0 ≠ 0) : {t | X ≤ t ∧ y t = 0}.Subsingleton := by
  have key : ∀ a b, X ≤ a → a < b → y a = 0 → y b = 0 → False := by
    intro a b ha hab hya hyb
    have ha0 : 0 ≤ a := hX.trans ha
    have hρc : ContinuousOn (rho F ε) (Icc 0 b) := (continuous_rho hFc).continuousOn
    have hsol := hy.toSturm hFc b
    obtain ⟨d, hd, hvd, hvne⟩ := exists_next_zero (fun t _ => (exp_pos _).ne') hρc
      (continuousOn_const.mul hρc) hsol (IsSol.exists_ne hFc hy hn le_rfl (by linarith))
      ⟨ha0, hab.le⟩ ⟨by linarith, le_rfl⟩ hab hya hyb
    have hsub : Icc a d ⊆ Icc 0 b := Icc_subset_Icc ha0 hd.2
    have hsub' : Icc a d ⊆ Ici 0 := fun t ht => le_trans ha0 ht.1
    -- the comparison function
    set Q₂ : ℝ → ℝ := fun t => rho F ε t * (ε * F t - 1) with hQ₂
    have hv : IsSturmSolOn (rho F ε) Q₂ (Icc a d) (fun t => exp (-t))
        (fun t => -(rho F ε t * exp (-t))) := fun t ht => by
      have ht0 : 0 ≤ t := le_trans ha0 ht.1
      have hρd := hasDerivAt_rho (ε := ε) hFc ht0
      have he := (hasDerivAt_neg t).exp
      constructor
      · refine he.hasDerivWithinAt.congr_deriv ?_
        have : rho F ε t ≠ 0 := (exp_pos _).ne'
        field_simp
      · refine ((hρd.mul he).neg).hasDerivWithinAt.congr_deriv ?_
        simp only [hQ₂]; ring
    have hFc' : ContinuousOn F (Icc a d) := hFc.mono hsub'
    have hρc' : Continuous (rho F ε) := continuous_rho hFc
    have hQ₂c : ContinuousOn Q₂ (Icc a d) := by
      show ContinuousOn (fun t => rho F ε t * (ε * F t - 1)) (Icc a d)
      fun_prop
    rcases sturm_comparison hd.1 (fun t _ => exp_pos _) (hρc.mono hsub)
      ((continuousOn_const.mul hρc).mono hsub) hQ₂c
      (fun t ht => by
        simp only [hQ₂, Pi.mul_apply]
        have h1 := hXF t (ha.trans ht.1)
        have hρ : 0 < rho F ε t := exp_pos _
        nlinarith [mul_le_mul_of_nonneg_left h1 hρ.le])
      (hsol.mono hsub) hv hya hvd hvne with ⟨c, -, hc⟩ | ⟨-, k, hk⟩
    · exact (exp_pos _).ne' hc
    · have h := (hk a (left_mem_Icc.mpr hd.1.le)).1
      rw [hya, mul_zero] at h
      exact (exp_pos _).ne' h
  intro s hs t ht
  rcases lt_trichotomy s t with h | h | h
  · exact (key s t hs.1 h hs.2 ht.2).elim
  · exact h
  · exact (key t s ht.1 h ht.2 hs.2).elim

/-- **Spacing of zeros.** On `[0, X]`, with `ρ_min ≤ ρ`, `εμρ ≤ q` and `m = √(q/ρ_min)`,
distinct zeros of a solution with `y'(0) ≠ 0` are at least `π/m` apart. -/
lemma zeros_spacing (hFc : ContinuousOn F (Ici 0)) {μ X pm q : ℝ} (hpm : 0 < pm) (hq : 0 < q)
    (hρ : ∀ t ∈ Icc 0 X, pm ≤ rho F ε t) (hQ : ∀ t ∈ Icc 0 X, ε * μ * rho F ε t ≤ q)
    {y y' : ℝ → ℝ} (hy : IsSol F ε μ y y') (hn : y' 0 ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbX : b ≤ X) (hya : y a = 0) (hyb : y b = 0) : π / √(q / pm) ≤ b - a := by
  set m := √(q / pm) with hm
  have hm0 : 0 < m := sqrt_pos.mpr (div_pos hq hpm)
  have hm2 : pm * m ^ 2 = q := by rw [hm, sq_sqrt (div_pos hq hpm).le]; field_simp
  have hρc : ContinuousOn (rho F ε) (Icc 0 b) := (continuous_rho hFc).continuousOn
  have hsol := hy.toSturm hFc b
  obtain ⟨d, hd, hvd, hvne⟩ := exists_next_zero (fun t _ => (exp_pos _).ne') hρc
    (continuousOn_const.mul hρc) hsol (IsSol.exists_ne hFc hy hn le_rfl (by linarith))
    ⟨ha, hab.le⟩ ⟨by linarith, le_rfl⟩ hab hya hyb
  have hsub : Icc a d ⊆ Icc 0 b := Icc_subset_Icc ha hd.2
  have hsubX : Icc a d ⊆ Icc 0 X := Icc_subset_Icc ha (hd.2.trans hbX)
  suffices π / m ≤ d - a by linarith [hd.2]
  by_contra hlt
  push Not at hlt
  have hsin : IsSturmSolOn (fun _ => pm) (fun _ => q) (Icc a d) (fun t => sin (m * (t - a)))
      (fun t => pm * (m * cos (m * (t - a)))) := fun t _ => by
    have hlin : HasDerivAt (fun s => m * (s - a)) m t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul m
    constructor
    · refine ((hasDerivAt_sin _).comp t hlin).hasDerivWithinAt.congr_deriv ?_
      field_simp
    · refine ((((hasDerivAt_cos _).comp t hlin).const_mul m).const_mul pm).hasDerivWithinAt
        |>.congr_deriv ?_
      rw [← hm2]; ring
  have hpos : ∀ t ∈ Ioc a d, 0 < sin (m * (t - a)) := fun t ht => by
    refine sin_pos_of_pos_of_lt_pi (mul_pos hm0 (by linarith [ht.1])) ?_
    calc m * (t - a) ≤ m * (d - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hm0.le
      _ < m * (π / m) := mul_lt_mul_of_pos_left hlt hm0
      _ = π := by field_simp
  rcases sturm_picone hd.1 (fun _ _ => hpm) (fun t ht => hρ t (hsubX ht)) continuousOn_const
    continuousOn_const (fun t ht => hQ t (hsubX ht)) (hsol.mono hsub) hsin hya hvd hvne with
    ⟨c, hc, hsc⟩ | ⟨k, hk⟩
  · exact (hpos c (Ioo_subset_Ioc_self hc)).ne' hsc
  · have h := hk d (right_mem_Icc.mpr hd.1.le)
    rw [hvd, mul_zero] at h
    exact (hpos d ⟨hd.1, le_rfl⟩).ne' h

/-- **Uniform bound on the number of zeros.** For every `M` there is `N` such that every solution
with `μ ≤ M` and `y'(0) ≠ 0` has finitely many zeros in `(0, ∞)`, at most `N`. -/
theorem zero_count_bound (hF : Drift F F' δ) (hε : 0 < ε) (M : ℝ) :
    ∃ N : ℕ, ∀ μ, μ ≤ M → ∀ y y' : ℝ → ℝ, IsSol F ε μ y y' → y' 0 ≠ 0 →
      (zeros y).Finite ∧ (zeros y).ncard ≤ N := by
  have hFc := hF.cont
  set M' := max M 1 with hM'
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- the far field
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((Drift.tendsto_atTop hF).eventually (eventually_ge_atTop ((ε * M' + 1) / ε)))
  set X₀ := max X 1 with hX₀
  have hX₀0 : 0 < X₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hXF : ∀ μ, μ ≤ M → ∀ ξ, X₀ ≤ ξ → ε * μ + 1 ≤ ε * F ξ := fun μ hμ ξ hξ => by
    have h1 := hX ξ (le_trans (le_max_left _ _) hξ)
    rw [div_le_iff₀ hε] at h1
    have : μ ≤ M' := hμ.trans (le_max_left _ _)
    nlinarith
  -- bounds for `ρ` on `[0, X₀]`
  have hρc : ContinuousOn (rho F ε) (Icc 0 X₀) := (continuous_rho hFc).continuousOn
  obtain ⟨tmin, -, htmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hX₀0.le) hρc
  obtain ⟨tmax, -, htmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hX₀0.le) hρc
  set pm := rho F ε tmin with hpm
  set q := ε * M' * rho F ε tmax with hq
  have hpm0 : 0 < pm := exp_pos _
  have hq0 : 0 < q := mul_pos (mul_pos hε hM'0) (exp_pos _)
  set h := π / √(q / pm) with hh
  have hh0 : 0 < h := div_pos pi_pos (sqrt_pos.mpr (div_pos hq0 hpm0))
  set K := ⌊X₀ / h⌋₊ with hK
  refine ⟨K + 2, fun μ hμ y y' hy hn => ?_⟩
  have hρ : ∀ t ∈ Icc 0 X₀, pm ≤ rho F ε t := fun t ht => htmin ht
  have hQ : ∀ t ∈ Icc 0 X₀, ε * μ * rho F ε t ≤ q := fun t ht => by
    have h1 : ε * μ ≤ ε * M' :=
      mul_le_mul_of_nonneg_left (hμ.trans (le_max_left _ _)) hε.le
    have h2 : rho F ε t ≤ rho F ε tmax := htmax ht
    have h3 := exp_pos (ε * FastMode.Phi F t)
    calc ε * μ * rho F ε t ≤ ε * M' * rho F ε t :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ ≤ ε * M' * rho F ε tmax :=
          mul_le_mul_of_nonneg_left h2 (mul_pos hε hM'0).le
  have htail := zeros_tail_subsingleton hFc hX₀0.le (hXF μ hμ) hy hn
  -- the coding map
  set f : ℝ → ℕ := fun z => if z < X₀ then ⌊z / h⌋₊ else K + 1 with hf
  have hmaps : ∀ z ∈ zeros y, f z ∈ (Finset.range (K + 2) : Set ℕ) := fun z hz => by
    simp only [Finset.coe_range, mem_Iio, hf]
    split_ifs with h1
    · have : ⌊z / h⌋₊ ≤ K := Nat.floor_le_floor (div_le_div_of_nonneg_right h1.le hh0.le)
      omega
    · omega
  have hinj : InjOn f (zeros y) := by
    intro z hz z' hz' hfz
    by_contra hne
    -- two distinct zeros; WLOG `z < z'`
    have hsep : ∀ a b, a ∈ zeros y → b ∈ zeros y → a < b → f a ≠ f b := by
      intro a b ha hb hab
      simp only [hf]
      by_cases hbX : b < X₀
      · have haX : a < X₀ := hab.trans hbX
        simp only [haX, hbX, ↓reduceIte]
        have hsp := zeros_spacing hFc hpm0 hq0 hρ hQ hy hn ha.1.le hab hbX.le ha.2 hb.2
        have h1 : a / h + 1 ≤ b / h := by
          rw [div_add_one hh0.ne', div_le_div_iff_of_pos_right hh0]; linarith
        have h2 : ⌊a / h⌋₊ + 1 ≤ ⌊b / h⌋₊ := by
          rw [← Nat.floor_add_one (div_nonneg ha.1.le hh0.le)]
          exact Nat.floor_le_floor h1
        omega
      · simp only [hbX, ↓reduceIte]
        by_cases haX : a < X₀
        · simp only [haX, ↓reduceIte]
          have : ⌊a / h⌋₊ ≤ K := Nat.floor_le_floor (div_le_div_of_nonneg_right haX.le hh0.le)
          omega
        · simp only [haX, ↓reduceIte]
          push Not at haX hbX
          exact absurd (htail ⟨haX, ha.2⟩ ⟨hbX, hb.2⟩) hab.ne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact hsep z z' hz hz' h1 hfz
    · exact hsep z' z hz' hz h1 hfz.symm
  have hfin : (zeros y).Finite :=
    Set.Finite.of_finite_image ((Finset.range (K + 2)).finite_toSet.subset
      (by rintro _ ⟨z, hz, rfl⟩; exact hmaps z hz)) hinj
  refine ⟨hfin, ?_⟩
  have := Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.range (K + 2)).finite_toSet
  rwa [Set.ncard_coe_finset, Finset.card_range] at this

/-! ### Interlacing of zeros -/

lemma sign_const_Ioi {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousOn f (Ioi a))
    (h : ∀ t, a < t → f t ≠ 0) : (∀ t, a < t → 0 < f t) ∨ (∀ t, a < t → f t < 0) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨t, ht, hft⟩, ⟨s, hs, hfs⟩⟩ := hc
  have hft' : f t < 0 := lt_of_le_of_ne hft (h t ht)
  have hfs' : 0 < f s := lt_of_le_of_ne hfs (h s hs).symm
  obtain ⟨c, hc, hfc⟩ := isPreconnected_Ioi.intermediate_value (a := t) (b := s) ht hs hf
    ⟨hft'.le, hfs'.le⟩
  exact h c hc hfc

/-- The Wronskian argument on a half-line `[a, ∞)`, for positive solutions. -/
lemma tail_core (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) {μ μ' : ℝ} (hμ : μ < μ')
    {φ φ' ψ ψ' : ℝ → ℝ} (hφ : IsSol F ε μ φ φ') (hψ : IsSol F ε μ' ψ ψ') {a : ℝ} (ha : 0 ≤ a)
    (hφa : φ a = 0) (hφp : ∀ t, a < t → 0 < φ t) (hψp : ∀ t, a < t → 0 < ψ t)
    (hW : Tendsto (W F ε φ φ' ψ ψ') atTop (𝓝 0)) : False := by
  have hWc := W_continuousOn hFc hφ hψ
  have hsub : Ici a ⊆ Ici 0 := Ici_subset_Ici.mpr ha
  have hsm : StrictMonoOn (W F ε φ φ' ψ ψ') (Ici a) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici a) (hWc.mono hsub) ?_
    rw [interior_Ici]
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt ha ht
    rw [(hasDerivAt_W hFc hφ hψ ht0).deriv]
    exact mul_pos (mul_pos hε (by linarith))
      (mul_pos (mul_pos (exp_pos _) (hφp t ht)) (hψp t ht))
  have hsubI : Icc a (a + 1) ⊆ Ici 0 := fun t ht => le_trans ha ht.1
  have hψa : 0 ≤ ψ a :=
    (nonneg_endpoints_of_pos (by linarith : a < a + 1) (hψ.continuousOn.1.mono hsubI)
      (fun t ht => hψp t ht.1)).1
  have hφ'a : 0 ≤ φ' a :=
    nonneg_of_hasDerivWithinAt_left (by linarith : a < a + 1) ((hφ a ha).1.mono hsubI) hφa
      (fun t ht => hφp t ht.1)
  have hWa : 0 ≤ W F ε φ φ' ψ ψ' a := by
    simp only [W, hφa, zero_mul, sub_zero]
    exact mul_nonneg (exp_pos _).le (mul_nonneg hφ'a hψa)
  have h1 := hsm (mem_Ici.mpr le_rfl) (show a + 1 ∈ Ici a by simp) (by linarith)
  have h2 : W F ε φ φ' ψ ψ' (a + 1) ≤ 0 :=
    ge_of_tendsto hW (eventually_atTop.mpr ⟨a + 1, fun t ht =>
      hsm.monotoneOn (show a + 1 ∈ Ici a by simp) (show t ∈ Ici a by simp; linarith) ht⟩)
  linarith

/-- **The last gap.** If `μ < μ'`, `φ` (for `μ`) vanishes at `a ≥ 0` and nowhere on `(a, ∞)`,
and both solutions are fast, then the solution `ψ` for `μ'` vanishes somewhere in `(a, ∞)`. -/
lemma tail_zero (hF : Drift F F' δ) (hε : 0 < ε) {μ μ' : ℝ} (hμ : μ < μ')
    {φ φ' ψ ψ' : ℝ → ℝ} (hφ : IsSol F ε μ φ φ') (hφn : φ' 0 ≠ 0)
    (hφo : φ =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) (hψ : IsSol F ε μ' ψ ψ') (hψn : ψ' 0 ≠ 0)
    (hψo : ψ =o[atTop] fun ξ => (ξ + δ) ^ (-μ')) {a : ℝ} (ha : 0 ≤ a) (hφa : φ a = 0)
    (hφne : ∀ t, a < t → φ t ≠ 0) : ∃ t, a < t ∧ ψ t = 0 := by
  have hFc := hF.cont
  by_contra hcon
  push Not at hcon
  have hsub : Ioi a ⊆ Ici 0 := fun t ht => le_trans ha (le_of_lt ht)
  have key : ∀ s₁ s₂ : ℝ, s₁ ≠ 0 → s₂ ≠ 0 → (∀ t, a < t → 0 < s₁ * φ t) →
      (∀ t, a < t → 0 < s₂ * ψ t) → False := by
    intro s₁ s₂ h₁ h₂ hp hq
    have hW := (W_tendsto hF hε (hφ.smul s₁) (Or.inr (mul_ne_zero h₁ hφn)) (hφo.const_mul_left s₁)
      (hψ.smul s₂) (Or.inr (mul_ne_zero h₂ hψn)) (hψo.const_mul_left s₂)).1
    exact tail_core hFc hε hμ (hφ.smul s₁) (hψ.smul s₂) ha (by simp [hφa]) hp hq hW
  rcases sign_const_Ioi (hφ.continuousOn.1.mono hsub) hφne with hp | hn <;>
    rcases sign_const_Ioi (hψ.continuousOn.1.mono hsub) hcon with hq | hm
  · exact key 1 1 one_ne_zero one_ne_zero (fun t ht => by simpa using hp t ht)
      (fun t ht => by simpa using hq t ht)
  · exact key 1 (-1) one_ne_zero (by norm_num) (fun t ht => by simpa using hp t ht)
      (fun t ht => by have := hm t ht; linarith)
  · exact key (-1) 1 (by norm_num) one_ne_zero (fun t ht => by have := hn t ht; linarith)
      (fun t ht => by simpa using hq t ht)
  · exact key (-1) (-1) (by norm_num) (by norm_num) (fun t ht => by have := hn t ht; linarith)
      (fun t ht => by have := hm t ht; linarith)

/-- **Oscillation theorem.** Let `μ < μ'` and let `φ`, `ψ` be fast solutions for `μ`, `μ'` with
`φ(0) = 0`, `φ'(0) ≠ 0`, `ψ'(0) ≠ 0`. Then `ψ` has strictly more zeros in `(0, ∞)` than `φ`: each
gap between consecutive zeros of `φ`, including the last, unbounded one, contains a zero of `ψ`. -/
theorem zeros_card_lt (hF : Drift F F' δ) (hε : 0 < ε) {μ μ' : ℝ} (hμ : μ < μ')
    {φ φ' ψ ψ' : ℝ → ℝ} (hφ : IsSol F ε μ φ φ') (hφ0 : φ 0 = 0) (hφn : φ' 0 ≠ 0)
    (hφo : φ =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) (hψ : IsSol F ε μ' ψ ψ') (hψn : ψ' 0 ≠ 0)
    (hψo : ψ =o[atTop] fun ξ => (ξ + δ) ^ (-μ')) :
    (zeros φ).ncard < (zeros ψ).ncard := by
  have hFc := hF.cont
  obtain ⟨N, hN⟩ := zero_count_bound hF hε μ'
  have hZ := (hN μ hμ.le φ φ' hφ hφn).1
  have hZψ := (hN μ' le_rfl ψ ψ' hψ hψn).1
  set Z := zeros φ with hZdef
  -- predecessors
  have hAfin : ∀ z, (insert (0:ℝ) (Z ∩ Iio z)).Finite := fun z => (hZ.inter_of_left _).insert 0
  set p : ℝ → ℝ := fun z => sSup (insert (0:ℝ) (Z ∩ Iio z)) with hp
  have hpmem : ∀ z, p z ∈ insert (0:ℝ) (Z ∩ Iio z) := fun z =>
    (insert_nonempty _ _).csSup_mem (hAfin z)
  have hple : ∀ z, ∀ x ∈ insert (0:ℝ) (Z ∩ Iio z), x ≤ p z := fun z x hx =>
    le_csSup (hAfin z).bddAbove hx
  have hp0 : ∀ z, 0 ≤ p z := fun z => hple z 0 (mem_insert _ _)
  have hφp : ∀ z, φ (p z) = 0 := fun z => by
    rcases hpmem z with h | h
    · rw [h]; exact hφ0
    · exact h.1.2
  have hgap : ∀ z ∈ Z, ∃ w, p z < w ∧ w < z ∧ ψ w = 0 := by
    intro z hz
    have hpz : p z < z := by
      rcases hpmem z with h | h
      · rw [h]; exact hz.1
      · exact h.2
    have hne : ∀ t ∈ Ioo (p z) z, φ t ≠ 0 := fun t ht h0 =>
      absurd (hple z t (mem_insert_of_mem _ ⟨⟨(hp0 z).trans_lt ht.1, h0⟩, ht.2⟩)) (not_le.mpr ht.1)
    have hρc : ContinuousOn (rho F ε) (Icc 0 z) := (continuous_rho hFc).continuousOn
    have hsub : Icc (p z) z ⊆ Icc 0 z := Icc_subset_Icc (hp0 z) le_rfl
    rcases sturm_comparison hpz (fun t _ => exp_pos _) (hρc.mono hsub)
      ((continuousOn_const.mul hρc).mono hsub) ((continuousOn_const.mul hρc).mono hsub)
      (fun t _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ.le hε.le)
        (exp_pos _).le)
      ((hφ.toSturm hFc z).mono hsub) ((hψ.toSturm hFc z).mono hsub) (hφp z) hz.2 hne with
      ⟨c, hc, hψc⟩ | ⟨hQ, -⟩
    · exact ⟨c, hc.1, hc.2, hψc⟩
    · exfalso
      have h := hQ z (right_mem_Icc.mpr hpz.le)
      have : ε * μ = ε * μ' := mul_right_cancel₀ (show rho F ε z ≠ 0 from (exp_pos _).ne') h
      have : μ = μ' := mul_left_cancel₀ hε.ne' this
      linarith
  choose! g hg using hgap
  -- the last gap
  have hPfin : (insert (0:ℝ) Z).Finite := hZ.insert 0
  set P := sSup (insert (0:ℝ) Z) with hP
  have hPmem : P ∈ insert (0:ℝ) Z := (insert_nonempty _ _).csSup_mem hPfin
  have hPle : ∀ x ∈ insert (0:ℝ) Z, x ≤ P := fun x hx => le_csSup hPfin.bddAbove hx
  have hP0 : 0 ≤ P := hPle 0 (mem_insert _ _)
  have hφP : φ P = 0 := by
    rcases hPmem with h | h
    · rw [h]; exact hφ0
    · exact h.2
  have hPne : ∀ t, P < t → φ t ≠ 0 := fun t ht h0 =>
    absurd (hPle t (mem_insert_of_mem _ ⟨hP0.trans_lt ht, h0⟩)) (not_le.mpr ht)
  obtain ⟨w, hw, hψw⟩ := tail_zero hF hε hμ hφ hφn hφo hψ hψn hψo hP0 hφP hPne
  -- counting
  have hinj : InjOn g Z := by
    intro z hz z' hz' hgz
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hple z' z (mem_insert_of_mem _ ⟨hz, h⟩)
      linarith [(hg z hz).2.1, (hg z' hz').1]
    · have := hple z z' (mem_insert_of_mem _ ⟨hz', h⟩)
      linarith [(hg z' hz').2.1, (hg z hz).1]
  have himg : g '' Z ⊆ zeros ψ := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hp0 z).trans_lt (hg z hz).1, (hg z hz).2.2⟩
  have hwnot : w ∉ g '' Z := by
    rintro ⟨z, hz, hzw⟩
    have h1 := (hg z hz).2.1
    have h2 := hPle z (mem_insert_of_mem _ hz)
    linarith
  have hsub : insert w (g '' Z) ⊆ zeros ψ := insert_subset ⟨hP0.trans_lt hw, hψw⟩ himg
  have hcard := Set.ncard_le_ncard hsub hZψ
  rw [Set.ncard_insert_of_notMem hwnot (hZ.image g), hinj.ncard_image] at hcard
  omega

/-! ### Discreteness of the spectrum -/

/-- For an eigenvalue `μ`, the normalised shooting solution `y_μ` (`y(0) = 0`, `y'(0) = 1`) is fast. -/
lemma dsol_fast (hF : Drift F F' δ) (hε : 0 < ε) {μ : ℝ} {φ φ' : ℝ → ℝ}
    (he : IsEigen F ε μ φ φ') :
    (dsol F ε μ).1 =o[atTop] fun ξ => (ξ + δ) ^ (-μ) := by
  have hFc := hF.cont
  obtain ⟨hy, hy0, hy1⟩ := dsol_spec (ε := ε) hFc μ
  set c := φ' 0 with hc
  have hc0 : c ≠ 0 := he.2.2.1
  have heq := IsSol.unique hFc he.1 (hy.smul c) (by rw [he.2.1, hy0, mul_zero])
    (by rw [hy1, mul_one])
  have h := (he.fast hF hε).const_mul_left c⁻¹
  refine h.congr' (eventually_atTop.mpr ⟨0, fun t ht => ?_⟩) EventuallyEq.rfl
  show c⁻¹ * φ t = _
  rw [(heq t ht).1]
  field_simp

/-- **Discreteness.** For every `M` only finitely many eigenvalues satisfy `μ ≤ M`. -/
theorem eigen_finite_below (hF : Drift F F' δ) (hε : 0 < ε) (M : ℝ) :
    {μ | μ ≤ M ∧ ∃ φ φ', IsEigen F ε μ φ φ'}.Finite := by
  have hFc := hF.cont
  obtain ⟨N, hN⟩ := zero_count_bound hF hε M
  set E := {μ | μ ≤ M ∧ ∃ φ φ', IsEigen F ε μ φ φ'} with hE
  set c : ℝ → ℕ := fun μ => (zeros (dsol F ε μ).1).ncard with hc
  have hmaps : ∀ μ ∈ E, c μ ∈ (Finset.range (N + 1) : Set ℕ) := by
    intro μ hμ
    obtain ⟨hy, -, hy1⟩ := dsol_spec (ε := ε) hFc μ
    have := (hN μ hμ.1 _ _ hy (by rw [hy1]; exact one_ne_zero)).2
    simp only [Finset.coe_range, mem_Iio, hc]
    omega
  have hlt : ∀ μ ∈ E, ∀ μ' ∈ E, μ < μ' → c μ < c μ' := by
    rintro μ ⟨-, φ, φ', he⟩ μ' ⟨-, ψ, ψ', he'⟩ h
    obtain ⟨hy, hy0, hy1⟩ := dsol_spec (ε := ε) hFc μ
    obtain ⟨hy', -, hy1'⟩ := dsol_spec (ε := ε) hFc μ'
    exact zeros_card_lt hF hε h hy hy0 (by rw [hy1]; exact one_ne_zero) (dsol_fast hF hε he)
      hy' (by rw [hy1']; exact one_ne_zero) (dsol_fast hF hε he')
  have hinj : InjOn c E := by
    intro μ hμ μ' hμ' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact (hlt μ hμ μ' hμ' h1).ne h
    · exact (hlt μ' hμ' μ hμ h1).ne h.symm
  exact Set.Finite.of_finite_image ((Finset.range (N + 1)).finite_toSet.subset
    (by rintro _ ⟨μ, hμ, rfl⟩; exact hmaps μ hμ)) hinj

/-- **Proposition 4, the spectrum, for a general drift.** Under `Drift` and `ε > 0`:
1. there is a lowest eigenvalue `μ₁ > 0`, with an eigenfunction positive on `(0, ∞)`;
2. only finitely many eigenvalues lie below any bound `M`, so the eigenvalues form an increasing
   sequence `q₁ < q₂ < ⋯` without finite accumulation points;
3. every eigenvalue is simple;
4. (oscillation) eigenfunctions of larger eigenvalues have strictly more zeros in `(0, ∞)`. -/
theorem prop4_discrete (hF : Drift F F' δ) (hε : 0 < ε) :
    ∃ μ₁, 0 < μ₁ ∧ (∃ φ φ', IsEigen F ε μ₁ φ φ' ∧ ∀ ξ, 0 < ξ → 0 < φ ξ) ∧
      (∀ μ, (∃ φ φ', IsEigen F ε μ φ φ') → μ₁ ≤ μ) ∧
      (∀ M, {μ | μ ≤ M ∧ ∃ φ φ', IsEigen F ε μ φ φ'}.Finite) ∧
      (∀ μ φ φ' ψ ψ', IsEigen F ε μ φ φ' → IsEigen F ε μ ψ ψ' →
        ∃ c, ∀ t ∈ Ici (0:ℝ), ψ t = c * φ t) ∧
      (∀ μ μ' φ φ' ψ ψ', μ < μ' → IsEigen F ε μ φ φ' → IsEigen F ε μ' ψ ψ' →
        (zeros φ).ncard < (zeros ψ).ncard) := by
  obtain ⟨μ₁, hμ₁, hg⟩ := exists_groundState hF hε
  obtain ⟨h1, h2, -, -, -⟩ := prop4_ground hF hε hg
  refine ⟨μ₁, hμ₁, ⟨_, _, h1, hg.pos⟩, fun μ ⟨φ, φ', he⟩ => ?_, eigen_finite_below hF hε,
    fun μ φ φ' ψ ψ' he he' => ?_, fun μ μ' φ φ' ψ ψ' h he he' => ?_⟩
  · by_contra hlt
    exact h2 μ (not_le.mp hlt) ⟨φ, φ', he⟩
  · obtain ⟨-, hmul⟩ := prop4_eigen hF hε he.1 (Or.inr he.2.2.1) (he.fast hF hε)
    obtain ⟨c, hc⟩ := hmul ψ ψ' he'
    exact ⟨c, fun t ht => (hc t ht).1⟩
  · exact zeros_card_lt hF hε h he.1 he.2.1 he.2.2.1 (he.fast hF hε) he'.1 he'.2.2.1
      (he'.fast hF hε)

/-! ### Infinitely many eigenvalues -/

/-- The number of zeros in `(0, ∞)` of the shooting solution `y_μ` (`y(0) = 0`, `y'(0) = 1`). -/
noncomputable def Zc (F : ℝ → ℝ) (ε μ : ℝ) : ℕ := (zeros (dsol F ε μ).1).ncard

lemma dsol_zeros_finite (hF : Drift F F' δ) (hε : 0 < ε) (μ : ℝ) :
    (zeros (dsol F ε μ).1).Finite := by
  obtain ⟨N, hN⟩ := zero_count_bound hF hε μ
  obtain ⟨hy, -, hy1⟩ := dsol_spec (ε := ε) hF.cont μ
  exact (hN μ le_rfl _ _ hy (by rw [hy1]; exact one_ne_zero)).1

/-- **Monotonicity of the zero count.** `μ ≤ μ'` implies `Z(μ) ≤ Z(μ')`. Every gap between
consecutive zeros of `y_μ`, starting at `0`, contains a zero of `y_{μ'}`. -/
theorem Zc_mono (hF : Drift F F' δ) (hε : 0 < ε) {μ μ' : ℝ} (h : μ ≤ μ') :
    Zc F ε μ ≤ Zc F ε μ' := by
  rcases h.eq_or_lt with rfl | hμ
  · exact le_rfl
  have hFc := hF.cont
  obtain ⟨hφ, hφ0, -⟩ := dsol_spec (ε := ε) hFc μ
  obtain ⟨hψ, -, -⟩ := dsol_spec (ε := ε) hFc μ'
  set φ := (dsol F ε μ).1
  set ψ := (dsol F ε μ').1
  have hZ := dsol_zeros_finite hF hε μ
  have hZψ := dsol_zeros_finite hF hε μ'
  set Z := zeros φ with hZdef
  have hAfin : ∀ z, (insert (0:ℝ) (Z ∩ Iio z)).Finite := fun z => (hZ.inter_of_left _).insert 0
  set p : ℝ → ℝ := fun z => sSup (insert (0:ℝ) (Z ∩ Iio z)) with hp
  have hpmem : ∀ z, p z ∈ insert (0:ℝ) (Z ∩ Iio z) := fun z =>
    (insert_nonempty _ _).csSup_mem (hAfin z)
  have hple : ∀ z, ∀ x ∈ insert (0:ℝ) (Z ∩ Iio z), x ≤ p z := fun z x hx =>
    le_csSup (hAfin z).bddAbove hx
  have hp0 : ∀ z, 0 ≤ p z := fun z => hple z 0 (mem_insert _ _)
  have hφp : ∀ z, φ (p z) = 0 := fun z => by
    rcases hpmem z with h | h
    · rw [h]; exact hφ0
    · exact h.1.2
  have hgap : ∀ z ∈ Z, ∃ w, p z < w ∧ w < z ∧ ψ w = 0 := by
    intro z hz
    have hpz : p z < z := by
      rcases hpmem z with h | h
      · rw [h]; exact hz.1
      · exact h.2
    have hne : ∀ t ∈ Ioo (p z) z, φ t ≠ 0 := fun t ht h0 =>
      absurd (hple z t (mem_insert_of_mem _ ⟨⟨(hp0 z).trans_lt ht.1, h0⟩, ht.2⟩)) (not_le.mpr ht.1)
    have hρc : ContinuousOn (rho F ε) (Icc 0 z) := (continuous_rho hFc).continuousOn
    have hsub : Icc (p z) z ⊆ Icc 0 z := Icc_subset_Icc (hp0 z) le_rfl
    rcases sturm_comparison hpz (fun t _ => exp_pos _) (hρc.mono hsub)
      ((continuousOn_const.mul hρc).mono hsub) ((continuousOn_const.mul hρc).mono hsub)
      (fun t _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ.le hε.le)
        (exp_pos _).le)
      ((hφ.toSturm hFc z).mono hsub) ((hψ.toSturm hFc z).mono hsub) (hφp z) hz.2 hne with
      ⟨c, hc, hψc⟩ | ⟨hQ, -⟩
    · exact ⟨c, hc.1, hc.2, hψc⟩
    · exfalso
      have h := hQ z (right_mem_Icc.mpr hpz.le)
      have : ε * μ = ε * μ' := mul_right_cancel₀ (show rho F ε z ≠ 0 from (exp_pos _).ne') h
      have : μ = μ' := mul_left_cancel₀ hε.ne' this
      linarith
  choose! g hg using hgap
  have hinj : InjOn g Z := by
    intro z hz z' hz' hgz
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hple z' z (mem_insert_of_mem _ ⟨hz, h⟩)
      linarith [(hg z hz).2.1, (hg z' hz').1]
    · have := hple z z' (mem_insert_of_mem _ ⟨hz', h⟩)
      linarith [(hg z' hz').2.1, (hg z hz).1]
  exact Set.ncard_le_ncard_of_injOn g (fun z hz => ⟨(hp0 z).trans_lt (hg z hz).1, (hg z hz).2.2⟩)
    hinj hZψ

/-- **Oscillation in a unit interval.** For every `a ≥ 0`, if `μ` is large then `y_μ` vanishes in
`[a, a + 1]` (Sturm–Picone comparison with `sin`). -/
theorem exists_zero_in (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) {a : ℝ} (ha : 0 ≤ a) :
    ∃ M, ∀ μ, M ≤ μ → ∃ ξ ∈ Icc a (a + 1), (dsol F ε μ).1 ξ = 0 := by
  have hρc : ContinuousOn (rho F ε) (Icc a (a + 1)) := (continuous_rho hFc).continuousOn
  obtain ⟨A₀, hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hρc
  set A := |A₀| + 1 with hA
  have hA0 : 0 < A := by positivity
  have hρA : ∀ t ∈ Icc a (a + 1), rho F ε t ≤ A := fun t ht => by
    have := hA₀ t ht
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < rho F ε t from exp_pos _)] at this
    linarith [le_abs_self A₀]
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : a ≤ a + 1)) hρc
  set m := rho F ε tm with hm
  have hm0 : 0 < m := exp_pos _
  have hρm : ∀ t ∈ Icc a (a + 1), m ≤ rho F ε t := fun t ht => hmin ht
  refine ⟨π ^ 2 * A / (ε * m), fun μ hμ => ?_⟩
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  set q := ε * μ * m with hq
  have hq0 : 0 < q := by positivity
  set ω := √(q / A) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.mpr (div_pos hq0 hA0)
  have hω2 : ω ^ 2 = q / A := Real.sq_sqrt (div_pos hq0 hA0).le
  have hπω : π ≤ ω := by
    rw [hω, ← Real.sqrt_sq Real.pi_pos.le]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hA0, hq]
    have := (div_le_iff₀ (by positivity : 0 < ε * m)).mp hμ
    nlinarith
  set b := a + π / ω with hb
  have hb1 : a < b := by have := div_pos Real.pi_pos hω0; linarith
  have hb2 : b ≤ a + 1 := by
    have : π / ω ≤ 1 := (div_le_one hω0).mpr hπω
    linarith
  have hsub : Icc a b ⊆ Icc a (a + 1) := Icc_subset_Icc le_rfl hb2
  have hsub0 : Icc a b ⊆ Icc 0 (a + 1) := hsub.trans (Icc_subset_Icc ha le_rfl)
  have hu : IsSturmSolOn (fun _ => A) (fun _ => q) (Icc a b) (fun t => Real.sin (ω * (t - a)))
      (fun t => A * (ω * Real.cos (ω * (t - a)))) := by
    intro t _
    have hlin : HasDerivAt (fun t => ω * (t - a)) ω t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul ω
    refine ⟨((Real.hasDerivAt_sin _).comp t hlin).hasDerivWithinAt.congr_deriv ?_,
      ((((Real.hasDerivAt_cos _).comp t hlin).const_mul ω).const_mul A).hasDerivWithinAt.congr_deriv
        ?_⟩
    · field_simp
    · have : A * ω ^ 2 = q := by rw [hω2]; field_simp
      linear_combination (-(Real.sin (ω * (t - a)))) * this
  obtain ⟨hy, -, -⟩ := dsol_spec (ε := ε) hFc μ
  have hv := (hy.toSturm hFc (a + 1)).mono hsub0
  have hu1 : Real.sin (ω * (a - a)) = 0 := by simp
  have hub : Real.sin (ω * (b - a)) = 0 := by
    rw [hb, show ω * (a + π / ω - a) = π by field_simp; ring, Real.sin_pi]
  have hu0 : ∀ t ∈ Ioo a b, Real.sin (ω * (t - a)) ≠ 0 := fun t ht => by
    refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos hω0 (by linarith [ht.1])) ?_).ne'
    calc ω * (t - a) < ω * (π / ω) := mul_lt_mul_of_pos_left (by linarith [ht.2]) hω0
      _ = π := by field_simp
  rcases sturm_picone hb1 (fun t _ => exp_pos _) (fun t ht => hρA t (hsub ht))
    (hρc.mono hsub) ((continuousOn_const.mul (continuous_rho hFc).continuousOn).mono hsub)
    (fun t ht => by
      have := hρm t (hsub ht)
      show q ≤ ε * μ * rho F ε t
      rw [hq]; exact mul_le_mul_of_nonneg_left this (by positivity))
    hu hv hu1 hub hu0 with ⟨c, hc, hvc⟩ | ⟨k, hk⟩
  · exact ⟨c, hsub (Ioo_subset_Icc_self hc), hvc⟩
  · refine ⟨a, left_mem_Icc.mpr (by linarith), ?_⟩
    rw [(hk a (left_mem_Icc.mpr hb1.le)), hu1, mul_zero]

/-- For every `k` there is `μ` with `Z(μ) ≥ k`. -/
theorem exists_Zc_ge (hF : Drift F F' δ) (hε : 0 < ε) (k : ℕ) : ∃ μ, k ≤ Zc F ε μ := by
  have hFc := hF.cont
  have hM : ∀ j : ℕ, ∃ M, ∀ μ, M ≤ μ → ∃ ξ ∈ Icc (2 * (j : ℝ) + 1) (2 * j + 1 + 1),
      (dsol F ε μ).1 ξ = 0 := fun j => exists_zero_in hFc hε (by positivity)
  choose M hM using hM
  set μ := ∑ j ∈ Finset.range k, |M j| with hμ
  have hle : ∀ j < k, M j ≤ μ := fun j hj =>
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (M i))
      (Finset.mem_range.mpr hj))
  have hξ : ∀ j < k, ∃ ξ, ξ ∈ Icc (2 * (j : ℝ) + 1) (2 * j + 1 + 1) ∧ (dsol F ε μ).1 ξ = 0 :=
    fun j hj => by obtain ⟨ξ, h1, h2⟩ := hM j μ (hle j hj); exact ⟨ξ, h1, h2⟩
  choose! ξ hξ using hξ
  refine ⟨μ, ?_⟩
  have hinj : InjOn ξ (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, mem_Iio] at hi hj
    have h1 := (hξ i hi).1
    have h2 := (hξ j hj).1
    rw [hij] at h1
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [h1.2, h2.1]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [h1.1, h2.2]
  have := Set.ncard_le_ncard_of_injOn ξ (fun j hj => by
    simp only [Finset.coe_range, mem_Iio] at hj
    exact ⟨by linarith [(hξ j hj).1.1, (show (0:ℝ) ≤ j from j.cast_nonneg)], (hξ j hj).2⟩)
    hinj (dsol_zeros_finite hF hε μ)
  rwa [Set.ncard_coe_finset, Finset.card_range] at this

/-- `Z(μ) = 0` for `μ ≤ 0`. -/
lemma Zc_nonpos (hF : Drift F F' δ) (hε : 0 < ε) {μ : ℝ} (hμ : μ ≤ 0) : Zc F ε μ = 0 := by
  have : zeros (dsol F ε μ).1 = ∅ := by
    ext t
    simp only [zeros, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun ht h0 => no_zero_of_nonpos hF.cont hε hμ ht h0
  rw [Zc, this, Set.ncard_empty]

end Nanofluid.Spectrum
