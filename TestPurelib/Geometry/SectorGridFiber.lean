module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.Fiber

/-! Ordinary-import clients for the original two-depth grid fiber. -/

namespace TestPurelib.Geometry.SectorGridFiber

open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- The bound applies to arbitrary quadrants, depths and actual mesh squares. -/
example (quarter : Quadrant) (meshDepth gridDepth : Nat)
    (square : Grid.Index (2 ^ meshDepth)) :
    (Grid.fiber quarter gridDepth square).length ≤
      (2 ^ gridDepth / 2 ^ meshDepth + 1) * (2 ^ gridDepth / 2 ^ meshDepth + 1) :=
  Grid.fiber_length_le quarter meshDepth gridDepth square

/-- A coarser mesh retains the four original lower corners at depth one. -/
example : (Grid.fiber 0 1 (meshDepth := 0) ((0, 0) : Grid.Index 1)).length = 4 := by decide

/-- A finer mesh retains the original zero corner at a coarser sample depth. -/
example : (Grid.fiber 3 0 (meshDepth := 1) ((0, 0) : Grid.Index 2)).length = 1 := by decide

/-- A sample on both mesh lines occurs in all four closed neighboring fibers. -/
example : ((1, 1) : Grid.Index 2) ∈ Grid.fiber 2 1 (meshDepth := 1) ((0, 0) : Grid.Index 2) ∧
    ((1, 1) : Grid.Index 2) ∈ Grid.fiber 2 1 (meshDepth := 1) ((0, 1) : Grid.Index 2) ∧
    ((1, 1) : Grid.Index 2) ∈ Grid.fiber 2 1 (meshDepth := 1) ((1, 0) : Grid.Index 2) ∧
    ((1, 1) : Grid.Index 2) ∈ Grid.fiber 2 1 (meshDepth := 1) ((1, 1) : Grid.Index 2) := by decide

end TestPurelib.Geometry.SectorGridFiber
