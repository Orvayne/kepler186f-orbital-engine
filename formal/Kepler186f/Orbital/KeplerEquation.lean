import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Kepler186f

/-- Kepler's equation in functional form: `M = E - e sin(E)`. -/
noncomputable def keplerFunction (e E : ℝ) : ℝ :=
  E - e * Real.sin E

/-- The derivative used by the Newton-Raphson iteration. -/
noncomputable def keplerDerivative (e E : ℝ) : ℝ :=
  1 - e * Real.cos E

/-- `keplerDerivative` is the actual derivative of the Kepler function. -/
theorem keplerFunction_hasDerivAt (e E : ℝ) :
    HasDerivAt (fun x : ℝ => keplerFunction e x) (keplerDerivative e E) E := by
  unfold keplerFunction keplerDerivative
  convert (hasDerivAt_id E).sub
      ((hasDerivAt_const E e).mul (Real.hasDerivAt_sin E)) using 1
  · funext x
    simp
  · ring

/-- At zero eccentricity the equation has the exact solution `E = M`. -/
theorem keplerFunction_e0 (M : ℝ) :
    keplerFunction 0 M = M := by
  unfold keplerFunction
  simp

/-- The derivative of the Kepler function is positive for `0 ≤ e < 1`. -/
theorem keplerDerivative_pos {e E : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    0 < keplerDerivative e E := by
  unfold keplerDerivative
  have hcos : Real.cos E ≤ 1 := Real.cos_le_one E
  have hmul : e * Real.cos E ≤ e := by
    nlinarith [Real.cos_le_one E]
  nlinarith

/-- Circular orbits solve Kepler's equation identically. -/
theorem circular_kepler_identity (M : ℝ) :
    keplerFunction 0 M - M = 0 := by
  rw [keplerFunction_e0 M]
  ring

end Kepler186f
