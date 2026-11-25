import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Mul
example (r g α β : ℝ) (hα : α ≠ 0) (hrg : r + 2 * g ≠ 0) :
  ((g * (r - g) * (2 * α ^ 3 - β ^ 3 + 1) + (g - 1) * β ^ 3 * α ^ 3 * (r + 2 * g)) * (α ^ 3 * (r + 2 * g)) - α ^ 3 * (r + 2 * g) * (-((α ^ 3 + β ^ 3 - 1) * (r - g)))) / (α ^ 3 * (r + 2 * g)) ^ 2 =
   β ^ 3 * (g - 1) + (r - g) * (g * (2 * α ^ 3 - β ^ 3 + 1) + α ^ 3 + β ^ 3 - 1) / (α ^ 3 * (r + 2 * g)) := by
  have hd : α ^ 3 * (r + 2 * g) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hα) hrg
  rw [eq_comm, add_div' _ _ _ hd, div_eq_div_iff hd (pow_ne_zero 2 hd)]
  ring
example (n₀ n₁ : ℝ) : HasDerivAt (fun φ : ℝ => n₀ + n₁ * φ) n₁ 0 := by
  have := (hasDerivAt_const (0:ℝ) n₀).add ((hasDerivAt_id (0:ℝ)).const_mul n₁)
  convert this using 1
  · funext x; simp
  · ring
