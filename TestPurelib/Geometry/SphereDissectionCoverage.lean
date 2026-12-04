module

import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection

/-!
# Retained original sphere coverage and actual dissection maps

Both original hemisphere charts and curved-face certificates remain the
supplied owners. The original selected triangle/cap inverse has bounded
parameters and recovers its same ambient point through the retained map
banks. Concrete pole and genuine cap-interior cases check both charts.
-/

namespace TestPurelib.Geometry.SphereDissectionCoverage

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection (Parameters Cover)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Retain the original twelve-curve boundary bank before constructing its original maps. -/
private def boundaries := Boundaries.ofQuadrants

/-- Retain the original four supplied arc preparations and their actual differential caches. -/
private def preparations := Boundaries.Preparations.ofDifferentials (Boundaries.Differentials.ofCurves boundaries)

/-- Retain the actual original four triangle maps for the same original quadrant indices. -/
private def triangleMaps := Triangle.Radial.Map.ofQuadrants

/-- Each supplied triangle map retains its same original quadrant construction. -/
private theorem triangleMaps_readback (index : Quadrant) :
    triangleMaps.get index = Triangle.Radial.Map.ofQuadrant index := Triangle.Radial.Map.ofQuadrants_get index

/-- Retain the actual original four cap maps on those same original prepared arc occurrences. -/
private def capMaps := Cap.Map.ofPreparations preparations

/-- Each supplied cap map retains its original prepared arc owner. -/
private theorem capMaps_readback (index : Quadrant) :
    capMaps.get index = Cap.Map.ofPrepared (preparations.get index) :=
  Cap.Map.ofPreparations_get preparations index

/-- Every original unit sphere point has an actual map reading in its same selected original curved face. -/
example (ambient : Vector3 Rational) (unit : ambient.quadrance = 1) :
    let covered := Cover.ofAmbient boundaries ambient unit
    Cells.position covered.2.face
      (Dissection.Parameters.mapPoint covered.2.2
        (triangleMaps.get (Cells.quadrant covered.2.face))
        (capMaps.get (Cells.quadrant covered.2.face))) = ambient := by
  let covered := Cover.ofAmbient boundaries ambient unit
  exact covered.2.map_position (preparations.get (Cells.quadrant covered.2.face))
    (triangleMaps_readback _) (capMaps_readback _)

/-- Adopting a supplied original curved face retains that complete original certificate. -/
example {ambient : Vector3 Rational} {chart : Coverage ambient} (covered : Cells.Coverage chart) :
    (Parameters.ofCoverage boundaries covered).1 = covered :=
  Parameters.ofCoverage_original boundaries covered

/-- The selected original inverse has the four actual original closed-square bounds. -/
example (ambient : Vector3 Rational) (unit : ambient.quadrance = 1) :
    let covered := Cover.ofAmbient boundaries ambient unit
    0 ≤ covered.2.squarePoint.x ∧ covered.2.squarePoint.x ≤ 1 ∧
      0 ≤ covered.2.squarePoint.y ∧ covered.2.squarePoint.y ≤ 1 := by
  exact (Cover.ofAmbient boundaries ambient unit).2.squarePoint_bounds

/-- The original lower pole is covered in its original primary face, with the actual collapsed triangle inverse. -/
private def south := Cover.ofAmbient boundaries (⟨0, 0, -1⟩ : Vector3 Rational) (by decide)

/-- The original upper pole is covered in its original opposite face, with the actual collapsed triangle inverse. -/
private def north := Cover.ofAmbient boundaries (⟨0, 0, 1⟩ : Vector3 Rational) (by decide)

/-- The original poles use different original face banks while retaining their actual zero inverse parameters. -/
example : south.2.face = Cells.primaryFace 0 ∧ north.2.face = Cells.oppositeFace 0 ∧
    south.2.squarePoint = (⟨0, 0⟩ : Point Rational) ∧ north.2.squarePoint = (⟨0, 0⟩ : Point Rational) := by decide

/-- The original disk point lies strictly between the actual triangle chord and outer circle. -/
private def capPoint : Point Rational := ⟨3 / 5, 3 / 5⟩

/-- The supplied original point has its actual independent disk admission. -/
private theorem capPoint_disk : InDisk capPoint := by
  change radiusSquared.eval (Point.environment capPoint) ≤ 1
  rewrite [radiusSquared_eval]
  decide

/-- The opposite original chart of the cap-interior point lies strictly above the equator. -/
private theorem upperHeight : 0 < (Opposite.position capPoint).s := by
  rewrite [Opposite.position_reflection, position_readback]
  change (0 : Rational) < -((3 / 5 * (3 / 5) + 3 / 5 * (3 / 5) - 1) /
    (1 + 3 / 5 * (3 / 5) + 3 / 5 * (3 / 5)))
  decide

/-- A genuine lower cap-interior point retains its original primary chart and rational inverse cache. -/
private def lowerCap := Cover.ofAmbient boundaries
  (Stereographic.position capPoint) (position_unit capPoint)

/-- A genuine upper cap-interior point retains its original opposite chart and rational inverse cache. -/
private def upperCap := Cover.ofAmbient boundaries
  (Opposite.position capPoint) (Opposite.position_unit capPoint)

/-- Both original charts preserve the same actual disk point without identifying their distinct face owners. -/
example : lowerCap.1.coordinates = (⟨3 / 5, 3 / 5⟩ : Point Rational) ∧
    upperCap.1.coordinates = (⟨3 / 5, 3 / 5⟩ : Point Rational) ∧
    lowerCap.2.face = Cells.primaryFace 0 ∧ upperCap.2.face = Cells.oppositeFace 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (Stereographic.cover (Stereographic.position capPoint) (position_unit capPoint)).coordinates = _
    rewrite [cover_position capPoint capPoint_disk]
    rfl
  · change (Stereographic.cover (Opposite.position capPoint) (Opposite.position_unit capPoint)).coordinates = _
    rewrite [cover_opposite_position capPoint capPoint_disk upperHeight]
    rfl
  · change (Parameters.ofChart boundaries
      (Stereographic.cover (Stereographic.position capPoint) (position_unit capPoint))).face = _
    rewrite [cover_position capPoint capPoint_disk]
    decide
  · change (Parameters.ofChart boundaries
      (Stereographic.cover (Opposite.position capPoint) (Opposite.position_unit capPoint))).face = _
    rewrite [cover_opposite_position capPoint capPoint_disk upperHeight]
    decide

/-- The actual selected cap inverses have their same computed nontrivial rational parameters in both hemispheres. -/
example : lowerCap.2.squarePoint = (⟨13 / 20, 2 / 3⟩ : Point Rational) ∧
    upperCap.2.squarePoint = (⟨13 / 20, 2 / 3⟩ : Point Rational) := by
  constructor
  · change (Parameters.ofChart boundaries
      (Stereographic.cover (Stereographic.position capPoint) (position_unit capPoint))).squarePoint = _
    rewrite [cover_position capPoint capPoint_disk]
    decide
  · change (Parameters.ofChart boundaries
      (Stereographic.cover (Opposite.position capPoint) (Opposite.position_unit capPoint))).squarePoint = _
    rewrite [cover_opposite_position capPoint capPoint_disk upperHeight]
    decide

end TestPurelib.Geometry.SphereDissectionCoverage
