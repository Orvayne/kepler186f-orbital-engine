import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Kepler186f.Orbital.Definitions

namespace Kepler186f

/-- Semi-minor axis `b = a √(1 - e²)`. -/
noncomputable def semiMinorAxis (a e : ℝ) : ℝ :=
  a * Real.sqrt (1 - e ^ 2)

/-- Periapsis distance `r_p = a(1-e)`. -/
def periapsis (a e : ℝ) : ℝ := a * (1 - e)

/-- Apoapsis distance `r_a = a(1+e)`. -/
def apoapsis (a e : ℝ) : ℝ := a * (1 + e)

theorem semiMinorAxis_e0 (a : ℝ) :
    semiMinorAxis a 0 = a := by
  unfold semiMinorAxis
  simp

theorem periapsis_apoapsis_e0 (a : ℝ) :
    periapsis a 0 = a ∧ apoapsis a 0 = a := by
  constructor
  · unfold periapsis
    ring
  · unfold apoapsis
    ring

theorem periapsis_lt_apoapsis {a e : ℝ}
    (ha : 0 < a) (he0 : 0 < e) :
    periapsis a e < apoapsis a e := by
  unfold periapsis apoapsis
  nlinarith [ha, he0]

/-- The orbital radius lies between periapsis and apoapsis for an ellipse. -/
theorem orbitalRadiusAtAnomaly_bounds {a e E : ℝ}
    (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    periapsis a e ≤ orbitalRadiusAtAnomaly a e E ∧
      orbitalRadiusAtAnomaly a e E ≤ apoapsis a e ∧
      0 < orbitalRadiusAtAnomaly a e E := by
  have hcosLower : -1 ≤ Real.cos E := Real.neg_one_le_cos E
  have hcosUpper : Real.cos E ≤ 1 := Real.cos_le_one E
  have hecosUpper : e * Real.cos E ≤ e :=
    by simpa using mul_le_mul_of_nonneg_left hcosUpper he0
  have hecosLower : -e ≤ e * Real.cos E := by
    calc
      -e = e * (-1) := by ring
      _ ≤ e * Real.cos E := mul_le_mul_of_nonneg_left hcosLower he0
  have hperiTerm : 1 - e ≤ 1 - e * Real.cos E := by linarith
  have hapoTerm : 1 - e * Real.cos E ≤ 1 + e := by linarith
  have hradiusTerm : 0 < 1 - e * Real.cos E := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold periapsis orbitalRadiusAtAnomaly
    exact mul_le_mul_of_nonneg_left hperiTerm ha.le
  · unfold apoapsis orbitalRadiusAtAnomaly
    exact mul_le_mul_of_nonneg_left hapoTerm ha.le
  · unfold orbitalRadiusAtAnomaly
    exact mul_pos ha hradiusTerm

end Kepler186f
