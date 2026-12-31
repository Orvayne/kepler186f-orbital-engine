import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Kepler's Third Law (algebraic form)

Scope: purely algebraic statements over `ℝ`. The orbital period is *defined* by
the formula `T = 2π √(a³ / (G (M + m)))`. The theorems below are consequences
of that definition. They are not an independent derivation from Newtonian
mechanics, and they say nothing about the C implementation or its inputs.

Variables and explicit assumptions:
* `G` : gravitational constant, `0 < G`
* `M` : primary mass, `0 < M`
* `m` : secondary mass, `0 ≤ m`
* `a` : semi-major axis, `0 < a`
-/

namespace Kepler186f

/-- Orbital period `T = 2π √(a³ / (G (M + m)))`, as a definition. -/
noncomputable def orbitalPeriod (G M m a : ℝ) : ℝ :=
  2 * Real.pi * Real.sqrt (a ^ 3 / (G * (M + m)))

/-- The denominator `G (M + m)` is positive under the stated assumptions. -/
theorem gravParam_pos {G M m : ℝ} (hG : 0 < G) (hM : 0 < M) (hm : 0 ≤ m) :
    0 < G * (M + m) :=
  mul_pos hG (add_pos_of_pos_of_nonneg hM hm)

/-- `T² = 4π² a³ / (G (M + m))`, a consequence of the definition of `orbitalPeriod`. -/
theorem orbitalPeriod_sq {G M m a : ℝ} (hG : 0 < G) (hM : 0 < M) (hm : 0 ≤ m)
    (ha : 0 < a) :
    orbitalPeriod G M m a ^ 2 = 4 * Real.pi ^ 2 * a ^ 3 / (G * (M + m)) := by
  have h : 0 ≤ a ^ 3 / (G * (M + m)) :=
    div_nonneg (pow_nonneg ha.le 3) (gravParam_pos hG hM hm).le
  unfold orbitalPeriod
  rw [mul_pow, Real.sq_sqrt h]
  ring

/-- Division-free form: `T² · (G (M + m)) = 4π² a³`. -/
theorem orbitalPeriod_sq_mul {G M m a : ℝ} (hG : 0 < G) (hM : 0 < M)
    (hm : 0 ≤ m) (ha : 0 < a) :
    orbitalPeriod G M m a ^ 2 * (G * (M + m)) = 4 * Real.pi ^ 2 * a ^ 3 :=
  (eq_div_iff (gravParam_pos hG hM hm).ne').mp (orbitalPeriod_sq hG hM hm ha)

/-- The orbital period is strictly positive. -/
theorem orbitalPeriod_pos {G M m a : ℝ} (hG : 0 < G) (hM : 0 < M)
    (hm : 0 ≤ m) (ha : 0 < a) :
    0 < orbitalPeriod G M m a := by
  have h : 0 < a ^ 3 / (G * (M + m)) :=
    div_pos (pow_pos ha 3) (gravParam_pos hG hM hm)
  unfold orbitalPeriod
  exact mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.mpr h)

end Kepler186f
