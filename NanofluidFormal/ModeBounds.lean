/-
Formalization of `paper/main.tex`, Appendix A: Lemma 2 (growth bound) and Proposition 2(c)
(curved stagnation flow with a temperature-proportional source: every solution decays).
-/
import NanofluidFormal.FarField

open Filter Topology Set Asymptotics Real

namespace Nanofluid.Modes

open Nanofluid.Asymptotic Nanofluid.FarField

/-- Core estimate: if `w'' = m w` and eventually `|λ² + m| ≤ 2Kλ` (`λ > 0`, `K ≥ 0`), then
`|w| + |w'| = O(e^{Kξ})`. -/
theorem growth_core {w w' w'' m : ℝ → ℝ} {lam K X₀ : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K)
    (hw : ∀ x ∈ Ioi X₀, HasDerivAt w (w' x) x) (hw' : ∀ x ∈ Ioi X₀, HasDerivAt w' (w'' x) x)
    (hode : ∀ x ∈ Ioi X₀, w'' x = m x * w x)
    (hm : ∀ᶠ x in atTop, |lam ^ 2 + m x| ≤ 2 * K * lam) :
    (fun x => |w x| + |w' x|) =O[atTop] fun x => exp (K * x) := by
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hm
  set X := max X₁ (X₀ + 1) with hXdef
  have hXX₀ : X₀ < X := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hin : ∀ x, X ≤ x → x ∈ Ioi X₀ := fun x hx => mem_Ioi.mpr (hXX₀.trans_le hx)
  set N : ℝ → ℝ := fun x => lam ^ 2 * w x ^ 2 + w' x ^ 2 with hN
  have hNd : ∀ x, X ≤ x → HasDerivAt N (2 * (lam ^ 2 + m x) * (w x * w' x)) x := by
    intro x hx
    have h1 := ((hw x (hin x hx)).pow 2).const_mul (lam ^ 2)
    have h2 := (hw' x (hin x hx)).pow 2
    refine (h1.fun_add h2).congr_deriv ?_
    rw [hode x (hin x hx)]
    push_cast
    ring
  have hN0 : ∀ x, 0 ≤ N x := fun x => by positivity
  -- `N e^{-2Kx}` is nonincreasing beyond `X`
  have hanti : AntitoneOn (fun x => N x * exp (-(2 * K * x))) (Ici X) := by
    have hmono : MonotoneOn (fun x => -(N x * exp (-(2 * K * x)))) (Ici X) := by
      refine monotoneOn_Ici_of_hasDerivAt
        (g' := fun x => -(2 * (lam ^ 2 + m x) * (w x * w' x) * exp (-(2 * K * x)) +
          N x * (exp (-(2 * K * x)) * -(2 * K))))
        (fun x hx => ((hNd x hx).continuousAt.mul (by fun_prop)).neg.continuousWithinAt)
        (fun x hx => by
          have h := (hNd x (le_of_lt hx)).fun_mul
            ((((hasDerivAt_id x).const_mul (2 * K)).fun_neg).exp)
          refine h.fun_neg.congr_deriv ?_
          simp only [id]; ring)
        (fun x hx => ?_)
      have hb := hX₁ x ((le_max_left _ _).trans (le_of_lt hx))
      have hww : 2 * lam * |w x * w' x| ≤ N x := by
        rw [abs_mul]
        nlinarith [sq_nonneg (lam * |w x| - |w' x|), sq_abs (w x), sq_abs (w' x),
          abs_nonneg (w x), abs_nonneg (w' x)]
      have hN'le : 2 * (lam ^ 2 + m x) * (w x * w' x) ≤ 2 * K * N x := by
        have : |2 * (lam ^ 2 + m x) * (w x * w' x)| ≤ 2 * K * N x := by
          rw [abs_mul, abs_mul, abs_two]
          calc 2 * |lam ^ 2 + m x| * |w x * w' x| ≤ 2 * (2 * K * lam) * |w x * w' x| := by
                gcongr
            _ = 2 * K * (2 * lam * |w x * w' x|) := by ring
            _ ≤ 2 * K * N x := by gcongr
        exact (le_abs_self _).trans this
      have he := exp_pos (-(2 * K * x))
      nlinarith
    intro a ha b hb hab
    have := hmono ha hb hab
    simp only at this
    linarith
  -- conclude
  refine IsBigO.of_bound ((1 + 1 / lam) * √(N X * exp (-(2 * K * X)))) ?_
  filter_upwards [eventually_ge_atTop X] with x hx
  have h1 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only at h1
  have hNx : N x ≤ N X * exp (-(2 * K * X)) * exp (2 * K * x) := by
    have := mul_le_mul_of_nonneg_right h1 (exp_pos (2 * K * x)).le
    rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this
  have hsq : √(N x) ≤ √(N X * exp (-(2 * K * X))) * exp (K * x) := by
    rw [show exp (K * x) = √(exp (2 * K * x)) by
      rw [show 2 * K * x = 2 * (K * x) by ring, ← sqrt_sq (exp_pos (K * x)).le, ← exp_nat_mul]
      norm_num]
    rw [← sqrt_mul (mul_nonneg (hN0 X) (exp_pos _).le)]
    exact sqrt_le_sqrt hNx
  have hw1 : |w x| ≤ √(N x) / lam := by
    rw [le_div_iff₀ hlam, ← abs_of_pos hlam, ← abs_mul, ← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg (w' x)])
  have hw2 : |w' x| ≤ √(N x) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg (w x), sq_nonneg lam])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos (exp_pos _)]
  calc |w x| + |w' x| ≤ √(N x) / lam + √(N x) := add_le_add hw1 hw2
    _ = (1 + 1 / lam) * √(N x) := by ring
    _ ≤ (1 + 1 / lam) * (√(N X * exp (-(2 * K * X))) * exp (K * x)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

/-- **Lemma 2 (growth bound).** If `w'' = m(ξ) w` with `m → m∞ ∈ ℝ`, then for every `η > 0`,
`|w| + |w'| = O(e^{(√(m∞⁺) + η) ξ})`. (Continuity of `m` is not needed.) -/
theorem growth_bound {w w' w'' m : ℝ → ℝ} {m∞ X₀ η : ℝ} (hη : 0 < η)
    (hw : ∀ x ∈ Ioi X₀, HasDerivAt w (w' x) x) (hw' : ∀ x ∈ Ioi X₀, HasDerivAt w' (w'' x) x)
    (hode : ∀ x ∈ Ioi X₀, w'' x = m x * w x) (hm : Tendsto m atTop (𝓝 m∞)) :
    (fun x => |w x| + |w' x|) =O[atTop] fun x => exp ((√(max m∞ 0) + η) * x) := by
  rcases le_or_lt 0 m∞ with h | h
  · -- `λ = √m∞ + η`, `K = λ`
    set lam := √m∞ + η
    have hlam : 0 < lam := by positivity
    have hsq : √m∞ ^ 2 = m∞ := sq_sqrt h
    have hlt : lam ^ 2 + m∞ < 2 * lam * lam := by
      have : m∞ < lam ^ 2 := by nlinarith [sqrt_nonneg m∞]
      nlinarith
    have hev : ∀ᶠ x in atTop, |lam ^ 2 + m x| ≤ 2 * lam * lam := by
      have h1 : ∀ᶠ x in atTop, lam ^ 2 + m x < 2 * lam * lam :=
        ((hm.const_add (lam ^ 2)).eventually (gt_mem_nhds hlt))
      have h2 : ∀ᶠ x in atTop, -(2 * lam * lam) < lam ^ 2 + m x :=
        ((hm.const_add (lam ^ 2)).eventually (lt_mem_nhds (by nlinarith)))
      filter_upwards [h1, h2] with x h1 h2
      exact abs_le.mpr ⟨h2.le, h1.le⟩
    have := growth_core hlam hlam.le hw hw' hode hev
    simpa [max_eq_left h] using this
  · -- `λ = √(-m∞)`, `K = η`
    set lam := √(-m∞)
    have hlam : 0 < lam := sqrt_pos.mpr (by linarith)
    have hsq : lam ^ 2 = -m∞ := sq_sqrt (by linarith)
    have hev : ∀ᶠ x in atTop, |lam ^ 2 + m x| ≤ 2 * η * lam := by
      have : Tendsto (fun x => lam ^ 2 + m x) atTop (𝓝 0) := by
        have := hm.const_add (lam ^ 2)
        rwa [hsq, neg_add_cancel] at this
      filter_upwards [this.eventually (Metric.closedBall_mem_nhds 0
        (show 0 < 2 * η * lam by positivity))] with x hx
      simpa [Real.dist_eq] using hx
    have := growth_core hlam hη.le hw hw' hode hev
    simpa [max_eq_right h.le] using this

end Nanofluid.Modes
