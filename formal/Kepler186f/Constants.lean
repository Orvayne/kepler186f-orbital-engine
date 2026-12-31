import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Kepler-186f model constants

This module records only normalized values and modeling assumptions. It does
not turn uncertain observations into mathematical facts.
-/

namespace Kepler186f

/-- The C configuration assumes a circular Kepler-186f orbit. -/
def assumedKepler186fEccentricity : ℝ := 0

/-- The C configuration's Earth-proxy Bond albedo. -/
def assumedKepler186fAlbedo : ℝ := 0.306

/-- The C configuration's Earth-proxy greenhouse forcing, in kelvin. -/
def assumedKepler186fGreenhouseDelta : ℝ := 33

/-- The C configuration's one-layer atmospheric emissivity. -/
def assumedKepler186fEmissivity : ℝ := 0.78

/-- A nonnegative Bond albedo is required by the model. -/
theorem assumedKepler186fAlbedo_nonneg :
    0 ≤ assumedKepler186fAlbedo := by
  unfold assumedKepler186fAlbedo
  norm_num

/-- The configured albedo is below one. -/
theorem assumedKepler186fAlbedo_lt_one :
    assumedKepler186fAlbedo < 1 := by
  unfold assumedKepler186fAlbedo
  norm_num

end Kepler186f
