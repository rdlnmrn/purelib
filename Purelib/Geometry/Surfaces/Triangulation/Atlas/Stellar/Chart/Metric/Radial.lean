module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Quadrature
public import Purelib.Geometry.Plane.Metric.Field.Admission.BoxCheck
public import Purelib.Geometry.Plane.Metric.Field.Admission.Composition
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Tactic.Ring

/-! # Metric inspection covering exactly the original parameter triangle -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Field (Admission)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The positive oriented affine frame returns the actual original two displacement columns. -/
private def frame (triangle : Triangle) : Matrix.Invertible Rational := by
  refine ⟨triangle.edgeMatrix, ?_⟩
  rw [triangle.edgeMatrix_readback]
  exact triangle.positive.ne'

/-- Map the standard ordered vertices to the three retained original triangle vertices. -/
private theorem radialAffine_vertices (triangle : Triangle) :
    let linear := RationalMap.Affine.ofMatrix triangle.edgeMatrix triangle.first
    linear.eval ⟨0, 0⟩ = triangle.first ∧ linear.eval ⟨1, 0⟩ = triangle.second ∧
      linear.eval ⟨0, 1⟩ = triangle.third := by
  dsimp only
  repeat rw [RationalMap.Affine.eval]
  rw [triangle.edgeMatrix_readback]
  refine ⟨?_, ?_, ?_⟩ <;> apply Point.ext <;>
    dsimp only [Vector.transform, Affine.translationPoint] <;> ring1

/-- Locate every original triangle point in the closed square of its radial chart.

The original affine inverse identifies the exact rational parameter. The
collapsed part of the map has a specified preimage at the first vertex.
-/
public def radialPreimage (triangle : Triangle) (point : Point Rational) (inside : triangle.Contains point) :
    {tag : Point Rational // Box.unit.Contains ⟨tag.x, tag.y⟩ ∧ triangle.radialMap.eval tag = point} := by
  let matrix := triangle.frame
  let offset := triangle.first
  let linear := RationalMap.Affine.ofMatrix matrix.matrix offset
  let inverse := RationalMap.Affine.ofMatrix matrix.inverse.matrix
    (Vector.transform matrix.inverse.matrix (Vector.opposite offset))
  let parameter := Radial.affineCoordinates inverse point
  have member : LiesOnTriangle point (linear.eval ⟨0, 0⟩) (linear.eval ⟨1, 0⟩) (linear.eval ⟨0, 1⟩) := by
    obtain ⟨first, second, third⟩ := triangle.radialAffine_vertices
    rw [show linear.eval ⟨0, 0⟩ = triangle.first from first,
      show linear.eval ⟨1, 0⟩ = triangle.second from second,
      show linear.eval ⟨0, 1⟩ = triangle.third from third]
    exact inside
  have covered := Radial.ofAffine_covers matrix offset (linear := linear) (inverse := inverse) rfl rfl point member
  exact ⟨parameter, ⟨covered.1, covered.2.1, covered.2.2.1, covered.2.2.2.1⟩, covered.2.2.2.2⟩

/-- Inspect the original field on its exact closed triangle without checking an enclosing exterior region.

This check composes the original scalar metric entries with the polynomial
square chart. The rank drop at the first vertex does not enter the metric
positivity check, which concerns the original Gram values at the images.
-/
public def checkRadialMetric (triangle : Triangle) (metric : Field) (depth : Nat) :
    Admission.BoxCheck Box.unit (metric.compose triangle.radialMap) depth :=
  Admission.prepareBox Box.unit (metric.compose triangle.radialMap) depth

/-- Every negative check inherits an actual excluded point inside the original triangle. -/
public theorem radialMetricViolation (triangle : Triangle) (metric : Field)
    (witness : Admission.BoxViolation Box.unit (metric.compose triangle.radialMap)) :
    triangle.Contains (triangle.radialMap.eval witness.point) ∧
      ¬ metric.Admitted (triangle.radialMap.eval witness.point) := by
  have inside := witness.inside
  refine ⟨?_, ?_⟩
  · rw [triangle.radialMap_eval]
    exact triangle.radialPoint_contains witness.point ⟨inside.1, inside.2.1⟩ inside.2.2
  · intro admitted
    let map := triangle.radialMap
    have defined := triangle.radialMap_defined witness.point
    exact witness.excluded ⟨metric.compose_defined map witness.point defined admitted.1,
      (metric.compose_form map witness.point defined admitted.1).symm ▸ admitted.2⟩

/-- Read all five original metric floors from the same paid radial check. -/
public def radialMetricAdmission (triangle : Triangle) {metric : Field}
    (retained : (metric.compose triangle.radialMap).Admission (Admission.BoxDomain Box.unit)) :
    metric.Admission triangle.Contains :=
  Field.Admission.ofUnitComposition triangle.radialMap triangle.radialMap_unitDenominators
    (fun point inside =>
      let selected := triangle.radialPreimage point inside
      ⟨selected.val, selected.property.1, selected.property.2⟩)
    retained

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle
