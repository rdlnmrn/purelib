module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Holonomy

/-!
# Purely rational octant parallel-transport holonomy example

Constructs the canonical stereographic octant boundaries and parallel-transported
fields on the round sphere without `CoherentNamed`, `RefinementProgram`, or
`periodProgram`, certifying exact quarter-turn holonomy in `Turn.Lifted 1`,
hemisphere/sphere Gauss–Bonnet turn sums (`1` and `2`), and rational spread `1`.
-/

public section

namespace Purelib.Examples.Geometry.Sphere.RationalHolonomy

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Space.Sphere.Stereographic.Sector (Boundaries)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Transport (Fields)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Holonomy

/-- The canonical twelve-curve rational boundary bank for the stereographic quadrants. -/
@[expose] def boundaries : Boundaries := Boundaries.ofQuadrants

/-- The exact parallel-transported field around a chosen quadrant from an initial vector. -/
@[expose] def transportedFields (quarter : Quadrant) (initial : Canonical) :
    Fields boundaries quarter initial :=
  Purelib.Geometry.Space.Sphere.Stereographic.Sector.Transport.prepare boundaries quarter initial

/-- Parallel transport of `1` around quadrant `0` yields the exact quarter-turn in `Turn.Lifted 1`. -/
theorem quadrantZero_unit_holonomy :
    Lifted.positiveTurn (by decide : (0 : Rational) < 1)
      (terminalDirection (transportedFields 0 1) (by decide)) = quarterTurn :=
  holonomy_unit_axis (transportedFields 0 1)

/-- Parallel transport of any nonzero vector `(x, y)` around any quadrant rotates its direction by
`quarterTurnDirection` and has rational spread `1`. -/
theorem quadrant_holonomy_summary (quarter : Quadrant) (initial : Canonical) (nonzero : initial ≠ 0) :
    Direction.multiply (by decide : (0 : Rational) < 1) quarterTurnDirection
      (initialDirection (transportedFields quarter initial) nonzero) =
      terminalDirection (transportedFields quarter initial) nonzero ∧
    let v := ((transportedFields quarter initial).curves.get 0).point 0
    let w := ((transportedFields quarter initial).curves.get 2).point 1
    (v.re * w.im - v.im * w.re) ^ 2 / ((v.re ^ 2 + v.im ^ 2) * (w.re ^ 2 + w.im ^ 2)) = 1 :=
  ⟨holonomy_direction (transportedFields quarter initial) nonzero,
   holonomy_spread_eq_one (transportedFields quarter initial) nonzero⟩

/-- Four octant holonomies equal one full turn (`χ = 1` for a hemisphere)
and eight equal two full turns (`χ(S²) = 2`). -/
theorem sphere_gauss_bonnet_turns :
    Lifted.sum (by decide : (0 : Rational) < 1) (fun _ : Fin 4 => quarterTurn) (List.ofFn id) =
      Lifted.fullTurn (by decide) ∧
    Lifted.sum (by decide : (0 : Rational) < 1) (fun _ : Fin 8 => quarterTurn) (List.ofFn id) =
      Lifted.integerTurns (by decide) 2 :=
  ⟨quarterTurn_compose_four, quarterTurn_compose_eight⟩

end Purelib.Examples.Geometry.Sphere.RationalHolonomy
