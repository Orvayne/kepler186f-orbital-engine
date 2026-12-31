import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Kepler186f

/-- Fourth power of the blackbody equilibrium temperature.
This avoids prematurely choosing a floating-point numerical fourth root.
The physical model assumes positive `sigma`, nonnegative flux, and
`0 ≤ albedo ≤ 1`.
-/
noncomputable def equilibriumTemperatureFourth (flux albedo sigma : ℝ) : ℝ :=
  flux * (1 - albedo) / (4 * sigma)

/-- Fourth-power form of the Sagan-Chyba-style one-layer atmosphere factor,
for the model's physical emissivity range `0 ≤ emissivity ≤ 1`.
-/
noncomputable def oneLayerFactorFourth (emissivity : ℝ) : ℝ :=
  (1 + emissivity / 2) / (1 - emissivity / 2)

theorem equilibriumTemperatureFourth_zero_albedo
    (flux sigma : ℝ) :
    equilibriumTemperatureFourth flux 0 sigma = flux / (4 * sigma) := by
  unfold equilibriumTemperatureFourth
  ring

theorem equilibriumTemperatureFourth_albedo_one
    (flux sigma : ℝ) :
    equilibriumTemperatureFourth flux 1 sigma = 0 := by
  unfold equilibriumTemperatureFourth
  simp

theorem oneLayerFactorFourth_pos
    (emissivity : ℝ) (he0 : 0 ≤ emissivity) (he1 : emissivity ≤ 1) :
    0 < oneLayerFactorFourth emissivity := by
  unfold oneLayerFactorFourth
  have den_pos : 0 < 1 - emissivity / 2 := by nlinarith
  exact div_pos (by nlinarith) den_pos

theorem oneLayerFactorFourth_gt_one
    (emissivity : ℝ) (he0 : 0 < emissivity) (he1 : emissivity ≤ 1) :
    1 < oneLayerFactorFourth emissivity := by
  unfold oneLayerFactorFourth
  have den_pos : 0 < 1 - emissivity / 2 := by nlinarith
  rw [lt_div_iff₀ den_pos]
  nlinarith

end Kepler186f
