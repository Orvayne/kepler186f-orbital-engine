import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

namespace Kepler186f

/-- Mean motion `n = 2π / T`, for a nonzero (physically positive) period. -/
noncomputable def meanMotion (T : ℝ) : ℝ :=
  2 * Real.pi / T

/-- Semi-major-axis Kepler relation for a two-body system. -/
noncomputable def orbitalRadiusAtAnomaly (a e E : ℝ) : ℝ :=
  a * (1 - e * Real.cos E)

/-- Vis-viva speed squared `μ (2/r - 1/a)`, for positive `r` and `a`. -/
noncomputable def visVivaSpeedSq (mu r a : ℝ) : ℝ :=
  mu * (2 / r - 1 / a)

/-- Flux factor relative to flux at the semi-major axis: `(a/r)^2`, for `r ≠ 0`. -/
noncomputable def relativeFluxFactor (a r : ℝ) : ℝ :=
  (a / r) ^ 2

theorem orbitalRadiusAtAnomaly_e0 (a E : ℝ) :
    orbitalRadiusAtAnomaly a 0 E = a := by
  unfold orbitalRadiusAtAnomaly
  simp

theorem relativeFluxFactor_e0 {a : ℝ} (ha : 0 < a) :
    relativeFluxFactor a a = 1 := by
  unfold relativeFluxFactor
  field_simp [ha.ne']

end Kepler186f
