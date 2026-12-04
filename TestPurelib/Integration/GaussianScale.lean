module

import Purelib.Integration.Polynomial.Gaussian.Cell.Scale

/-! Exact Gaussian scaling preserves actual nonempty observations and pays
squared local errors on the original ordered integration cells. -/

namespace TestPurelib.Integration.GaussianScale

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic
open Purelib.Polynomial.Ascending.Gaussian

/-- Retain an actual nonconstant complex source reading against an exact constant polynomial. -/
private def observation : LocalObservation (Basic.constant (⟨2, 1⟩ : Canonical)) 1 where
  parameter := 1 / 3
  integrandReading := ⟨3, 1⟩
  error := 1
  decomposition := by decide
  error_le := by decide

/-- Retain the original cell with its nonempty certified observation list and nonreal displacement. -/
private def cell : CellModel where
  start := 0
  finish := ⟨1, 1⟩
  polynomial := Basic.constant ⟨2, 1⟩
  localAllowance := 1
  localAllowance_nonneg := by decide
  observations := [observation]

/-- Cache one actual complex-scaled original integration cell. -/
private def scaled := cell.scale (⟨2, 1⟩ : Canonical)

/-- The actual original observation survives with its parameter, scaled reading and true scaled residual. -/
theorem retained_observation : scaled.observations.map (fun value =>
    (value.parameter, value.integrandReading, value.error)) =
      [(1 / 3, (⟨5, 5⟩ : Canonical), (⟨2, 1⟩ : Canonical))] := by
  decide

/-- The genuine complex factor multiplies both local and displacement-weighted allowances by its squared norm five. -/
theorem squared_payment : scaled.localAllowance = 5 ∧ scaled.weightedAllowance = 10 := by decide

/-- Coefficient integration on the actual scaled cell reads the scaled original integral. -/
theorem actual_scaled_integral : scaled.integralSample = (⟨-1, 7⟩ : Canonical) := by
  change (cell.scale (⟨2, 1⟩ : Canonical)).integralSample = _
  rw [CellModel.scale_integralSample]
  decide

/-- Exact minus-i scaling preserves the original cell endpoints, observation count and local allowance. -/
theorem unit_factor :
    let result := cell.scale (⟨0, -1⟩ : Canonical)
    result.start = cell.start ∧ result.finish = cell.finish ∧
      result.observations.length = 1 ∧ result.localAllowance = cell.localAllowance := by decide

end TestPurelib.Integration.GaussianScale
