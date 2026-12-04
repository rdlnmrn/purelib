module

import Purelib.Geometry.Space.Sphere.Stereographic.Coverage
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Space.Sphere.Stereographic.Transition
import Purelib.Geometry.Plane.Point.Basic
import Purelib.LinearAlgebra.Coordinates3.Vector.Rational

/-!
# Actual sphere chart coverage from original ambient unit vectors

Every supplied original ambient unit vector obtains a certified hemisphere
chart with retained inverse coordinates. Both poles, equator and off-axis
point exercise the actual denominators, round trips and closed-disk boundary
conditions without a radial inverse or chord-triangle interpretation.
-/

namespace TestPurelib.Geometry.SphereCoverage

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The original off-axis ambient point has positive height and all three coordinates nonzero. -/
private def ambient : Vector3 Rational := ⟨2 / 3, 2 / 3, 1 / 3⟩

/-- The original ambient quadrance is checked independently of chart inversion. -/
private theorem unit : ambient.quadrance = 1 := by decide

/-- Both original chart inverse denominators are nonzero at the same off-axis ambient owner. -/
example : 1 - ambient.s ≠ 0 ∧ 1 + ambient.s ≠ 0 :=
  ⟨Stereographic.inverse_denominator ambient (by decide), Opposite.inverse_denominator ambient (by decide)⟩

/-- The actual primary inverse recovers the original off-axis plane coordinates. -/
example : Stereographic.inverse ambient = (⟨1, 1⟩ : Point Rational) := by decide

/-- The actual opposite inverse reads the same original ambient coordinates with their signed pole convention. -/
example : Opposite.inverse ambient = (⟨1 / 2, -1 / 2⟩ : Point Rational) := by decide

/-- Actual primary position agrees with every original ambient unit owner outside its excluded north pole. -/
example (original : Vector3 Rational) (unit : original.quadrance = 1) (domain : original.s ≠ 1) :
    Stereographic.position (Stereographic.inverse original) = original :=
  Stereographic.position_inverse original unit domain

/-- Actual opposite position agrees with every original ambient unit owner outside its excluded south pole. -/
example (original : Vector3 Rational) (unit : original.quadrance = 1) (domain : original.s ≠ -1) :
    Opposite.position (Opposite.inverse original) = original := Opposite.position_inverse original unit domain

/-- Every original primary plane point is recovered by its actual ambient-coordinate inverse. -/
example (point : Point Rational) : Stereographic.inverse (Stereographic.position point) = point :=
  Stereographic.inverse_position point

/-- Every original opposite plane point is recovered by its same actual signed-coordinate inverse. -/
example (point : Point Rational) : Opposite.inverse (Opposite.position point) = point := Opposite.inverse_position point

/-- The original primary position's opposite inverse is the actual retained rational overlap map. -/
example (point : Point Rational) (overlap : Transition.Overlap point) :
    Opposite.inverse (Stereographic.position point) = Transition.map.eval point :=
  Stereographic.opposite_inverse_transition point overlap

/-- The original opposite position's primary inverse is that same actual self-inverse overlap. -/
example (point : Point Rational) (overlap : Transition.Overlap point) :
    Stereographic.inverse (Opposite.position point) = Transition.map.eval point :=
  Stereographic.primary_inverse_transition point overlap

/-- Construct the actual selected original hemisphere chart and its inverse-coordinate cache once. -/
private def covered := Stereographic.cover ambient unit

/-- The same original selected cache reads the actual opposite half-coordinate point. -/
example : covered.coordinates = (⟨1 / 2, -1 / 2⟩ : Point Rational) := by decide

/-- The positive-height original owner selects the opposite constructor with its actual stored inverse point. -/
example : covered = Coverage.opposite ambient unit (by decide) := rfl

/-- The same selected chart reads its original ambient owner through the retained position certificate. -/
example : covered.position = ambient := covered.position_eq

/-- The actual selected original inverse-coordinate cache lies in its closed unit disk. -/
example : InDisk covered.coordinates := covered.inDisk

/-- Every original rational ambient unit point has a constructed actual chart-position readback. -/
example (original : Vector3 Rational) (unit : original.quadrance = 1) :
    (Stereographic.cover original unit).position = original := (Stereographic.cover original unit).position_eq

/-- Every such same selected cache has a proved actual hemisphere-disk admission. -/
example (original : Vector3 Rational) (unit : original.quadrance = 1) :
    InDisk (Stereographic.cover original unit).coordinates := (Stereographic.cover original unit).inDisk

/-- The actual north pole is covered by the opposite chart's retained center coordinates. -/
example : (Stereographic.cover (⟨0, 0, 1⟩ : Vector3 Rational) (by decide)).coordinates =
    (⟨0, 0⟩ : Point Rational) := by decide

/-- The actual south pole is covered by the primary chart's retained center coordinates. -/
example : (Stereographic.cover (⟨0, 0, -1⟩ : Vector3 Rational) (by decide)).coordinates =
    (⟨0, 0⟩ : Point Rational) := by decide

/-- The exact equator convention selects the primary unit-disk boundary point. -/
example : (Stereographic.cover (⟨1, 0, 0⟩ : Vector3 Rational) (by decide)).coordinates =
    (⟨1, 0⟩ : Point Rational) := by decide

/-- The primary chart's actual disk condition is precisely its original lower-hemisphere sign. -/
example (point : Point Rational) : InDisk point ↔ (Stereographic.position point).s ≤ 0 :=
  Stereographic.disk_iff_lower point

/-- The opposite chart's actual disk condition is precisely its original upper-hemisphere sign. -/
example (point : Point Rational) : InDisk point ↔ 0 ≤ (Opposite.position point).s := Opposite.disk_iff_upper point

/-- The actual primary unit-circle boundary identifies the original ambient equator. -/
example (point : Point Rational) : Stereographic.radiusSquared.eval (Point.environment point) = 1 ↔
    (Stereographic.position point).s = 0 := Stereographic.circle_iff_equator point

/-- The actual opposite unit-circle boundary identifies that same original ambient equator. -/
example (point : Point Rational) : Stereographic.radiusSquared.eval (Point.environment point) = 1 ↔
    (Opposite.position point).s = 0 := Opposite.circle_iff_equator point

/-- The off-axis positive-height owner has an actual admitted opposite inverse disk reading. -/
example : InDisk (Opposite.inverse ambient) :=
  (Opposite.inverse_disk_iff_upper ambient unit (by decide)).mpr (by decide)

/-- Its actual primary inverse is outside the closed hemisphere disk, while still recovering the same ambient point. -/
example : ¬ InDisk (Stereographic.inverse ambient) := by
  intro disk
  exact (by decide : ¬ (ambient.s ≤ 0)) ((Stereographic.inverse_disk_iff_lower ambient unit (by decide)).mp disk)

end TestPurelib.Geometry.SphereCoverage
