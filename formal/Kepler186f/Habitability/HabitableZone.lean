import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Kepler186f

/-- Conservative or optimistic HZ membership is an interval test. -/
def insideHabitableZone (distance : ℝ) (innerOuter : ℝ × ℝ) : Prop :=
  innerOuter.1 ≤ distance ∧ distance ≤ innerOuter.2

/-- Midpoint of an inner/outer HZ boundary pair. -/
noncomputable def habitableZoneMidpoint (inner outer : ℝ) : ℝ :=
  (inner + outer) / 2

/-- Width of an inner/outer HZ boundary pair. -/
def habitableZoneWidth (inner outer : ℝ) : ℝ :=
  outer - inner

theorem habitableZoneMidpoint_bounds
    {inner outer : ℝ} (h : inner ≤ outer) :
    inner ≤ habitableZoneMidpoint inner outer ∧
      habitableZoneMidpoint inner outer ≤ outer := by
  unfold habitableZoneMidpoint
  constructor <;> nlinarith

/-- The closed habitable-zone interval is nonempty exactly when its boundaries
are ordered; its midpoint is a witness.
-/
theorem habitableZone_interval_nonempty_iff {inner outer : ℝ} :
    (∃ distance, insideHabitableZone distance (inner, outer)) ↔ inner ≤ outer := by
  constructor
  · rintro ⟨distance, hinner, houter⟩
    exact le_trans hinner houter
  · intro h
    exact ⟨habitableZoneMidpoint inner outer,
      (habitableZoneMidpoint_bounds h).1, (habitableZoneMidpoint_bounds h).2⟩

theorem habitableZoneWidth_nonneg
    {inner outer : ℝ} (h : inner ≤ outer) :
    0 ≤ habitableZoneWidth inner outer := by
  unfold habitableZoneWidth
  nlinarith

end Kepler186f
