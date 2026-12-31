import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

namespace Kepler186f

/-- Inverse-square stellar flux, for a positive orbital distance. -/
noncomputable def stellarFlux (luminosity r : ℝ) : ℝ :=
  luminosity / (4 * Real.pi * r ^ 2)

/-- Fraction of incident power absorbed by a spherical planet.
For physical inputs, use positive radii and `0 ≤ albedo ≤ 1`.
-/
noncomputable def absorbedPower
    (luminosity r planetRadius albedo : ℝ) : ℝ :=
  stellarFlux luminosity r * Real.pi * planetRadius ^ 2 * (1 - albedo)

theorem flux_e0_periapsis_equal_apoapsis
    (luminosity a : ℝ) :
    luminosity / (4 * Real.pi * (a * (1 - 0)) ^ 2)
      = luminosity / (4 * Real.pi * (a * (1 + 0)) ^ 2) := by
  simp

theorem absorbedPower_formula
    (luminosity r planetRadius albedo : ℝ) :
    absorbedPower luminosity r planetRadius albedo =
      luminosity * planetRadius ^ 2 * (1 - albedo) / (4 * r ^ 2) := by
  unfold absorbedPower stellarFlux
  field_simp

theorem absorbedPower_zero_albedo
    (luminosity r planetRadius : ℝ) :
    absorbedPower luminosity r planetRadius 0 =
      luminosity * planetRadius ^ 2 / (4 * r ^ 2) := by
  rw [absorbedPower_formula]
  ring

theorem absorbedPower_albedo_one
    (luminosity r planetRadius : ℝ) :
    absorbedPower luminosity r planetRadius 1 = 0 := by
  unfold absorbedPower stellarFlux
  simp

end Kepler186f
