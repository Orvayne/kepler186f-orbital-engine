import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Kepler186f

/-- Simplified tidal-heating coefficient for the Peale-type model.
The remaining dimensional factors are kept explicit by the caller. Its
physical interpretation assumes `k2 ≥ 0`, `Q > 0`, and `e ≥ 0`.
-/
noncomputable def tidalHeatingCoefficient (k2 Q eccentricity : ℝ) : ℝ :=
  (21 / 2) * (k2 / Q) * eccentricity ^ 2

/-- Fluid-body Roche limit in density form, for positive densities and radius. -/
noncomputable def rocheLimit (factor rhoPrimary rhoPlanet radiusPrimary : ℝ) : ℝ :=
  factor * radiusPrimary * (rhoPrimary / rhoPlanet) ^ (1 / 3 : ℝ)

theorem tidalHeating_zero_eccentricity (k2 Q : ℝ) :
    tidalHeatingCoefficient k2 Q 0 = 0 := by
  unfold tidalHeatingCoefficient
  ring

theorem tidalHeating_pos_for_eccentricity
    {k2 Q e : ℝ} (hk2 : 0 < k2) (hQ : 0 < Q)
    (he : 0 < e) :
    0 < tidalHeatingCoefficient k2 Q e := by
  unfold tidalHeatingCoefficient
  have he2 : 0 < e ^ 2 := pow_pos he 2
  positivity

theorem tidalHeating_even (k2 Q e : ℝ) :
    tidalHeatingCoefficient k2 Q e =
      tidalHeatingCoefficient k2 Q (-e) := by
  unfold tidalHeatingCoefficient
  simp

end Kepler186f
