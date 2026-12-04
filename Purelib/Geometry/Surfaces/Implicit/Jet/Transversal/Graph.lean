module

public import Purelib.Geometry.Surfaces.Implicit.Jet
public import Purelib.Geometry.Surfaces.Implicit.Jet.Transversal
public import Purelib.Geometry.Plane.Metric.Pullback
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Coordinate change from an implicit transversal to an axis graph

The original corrected tangents lie in the gradient's annihilator. When
the third gradient component is nonzero, the first two components of each
corrected column give its exact coordinates in the axis graph basis.
-/

namespace Purelib.Geometry.Surfaces.Implicit.Transversal

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Space
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- A corrected tangent is the exact axis-graph tangent with the same first two components.

The original gradient and nonzero dependent partial determine the last
component, and the transversal derivative certifies orthogonality.
-/
public theorem tangent_eq_graph_coordinates (gradient transversal direction : Vector3 Rational)
    (regular : gradient.dot transversal ≠ 0) (axisRegular : gradient.s ≠ 0) :
    let corrected := tangent gradient transversal direction
    let slope := Graph.slope gradient
    corrected = Face.Chart.coordinates (Graph.tangentX slope) (Graph.tangentY slope)
      ⟨corrected.t, corrected.r⟩ := by
  let corrected := tangent gradient transversal direction
  let slope := Graph.slope gradient
  have orthogonal : gradient.dot corrected = 0 := dot_tangent gradient transversal direction regular
  have slopes := Graph.slope_mul gradient axisRegular
  have vertical : corrected.s = corrected.t * slope.x + corrected.r * slope.y := by
    apply Fraction.Field.mul_right_cancel_of_ne axisRegular
    calc
      _ = gradient.dot corrected - (gradient.t * corrected.t + gradient.r * corrected.r) := by
        unfold Vector3.dot
        ring1
      _ = corrected.t * (-gradient.t) + corrected.r * (-gradient.r) := by
        rw [orthogonal]
        ring1
      _ = corrected.t * (slope.x * gradient.s) + corrected.r * (slope.y * gradient.s) := by
        change _ = corrected.t * ((Graph.slope gradient).x * gradient.s) +
          corrected.r * ((Graph.slope gradient).y * gradient.s)
        rw [slopes.1, slopes.2]
      _ = _ := by ring1
  change corrected = Face.Chart.coordinates (Graph.tangentX slope) (Graph.tangentY slope) ⟨corrected.t, corrected.r⟩
  apply Vector3.ext
  · dsimp only [Face.Chart.coordinates, Graph.tangentX, Graph.tangentY, Vector3.add, Vector3.scale]
    ring1
  · dsimp only [Face.Chart.coordinates, Graph.tangentX, Graph.tangentY, Vector3.add, Vector3.scale]
    ring1
  · exact vertical

/-- The columns of the original chart in the first two axis-graph coordinates. -/
@[expose] public def graphJacobian (gradient transversal first second : Vector3 Rational) : Matrix Rational :=
  let left := tangent gradient transversal first
  let right := tangent gradient transversal second
  ⟨left.t, right.t, left.r, right.r⟩

/-- The exact signed determinant uses the horizontal coordinate minor of the two original tangents. -/
public theorem graphJacobian_determinant (gradient transversal first second : Vector3 Rational) :
    let left := tangent gradient transversal first
    let right := tangent gradient transversal second
    (graphJacobian gradient transversal first second).determinant = left.t * right.r - right.t * left.r :=
  (rfl)

/-- The Gram matrix of two coordinate combinations is the pullback of the original basis Gram matrix. -/
private theorem gram_coordinates (first second : Vector3 Rational) (left right : Point Rational) :
    Face.Chart.gram (Face.Chart.coordinates first second left) (Face.Chart.coordinates first second right) =
      (Face.Chart.gram first second).pullback ⟨left.x, right.x, left.y, right.y⟩ := by
  apply Gram.eq_of_matrix_eq
  apply Matrix.ext <;>
    dsimp only [Face.Chart.gram, Face.Chart.coordinates, Gram.pullback, Gram.ofCoefficients, Gram.ofMatrix,
      Matrix.mul, Matrix.transpose, Vector3.add, Vector3.scale, Vector3.dot, Vector3.quadrance] <;>
    ring1

/-- The original implicit chart's metric is the axis graph Gram form pulled back by the exact Jacobian.

The relation keeps the two actual corrected tangents. The fixed-axis basis
uses the original gradient at the same point.
-/
public theorem gram_graph_pullback (gradient transversal first second : Vector3 Rational)
    (regular : gradient.dot transversal ≠ 0) (axisRegular : gradient.s ≠ 0) :
    gram gradient transversal first second =
      (Graph.gram (Graph.slope gradient)).pullback (graphJacobian gradient transversal first second) := by
  let left := tangent gradient transversal first
  let right := tangent gradient transversal second
  let slope := Graph.slope gradient
  let alongX := Graph.tangentX slope
  let alongY := Graph.tangentY slope
  rw [gram_eq]
  change Face.Chart.gram left right = (Graph.gram slope).pullback ⟨left.t, right.t, left.r, right.r⟩
  calc
    _ = Face.Chart.gram (Face.Chart.coordinates alongX alongY ⟨left.t, left.r⟩)
        (Face.Chart.coordinates alongX alongY ⟨right.t, right.r⟩) :=
      congrArg₂ Face.Chart.gram (tangent_eq_graph_coordinates gradient transversal first regular axisRegular)
        (tangent_eq_graph_coordinates gradient transversal second regular axisRegular)
    _ = _ := gram_coordinates alongX alongY ⟨left.t, left.r⟩ ⟨right.t, right.r⟩

/-- The chart Gram determinant is the graph Gram determinant times the exact squared coordinate determinant. -/
public theorem gram_graph_determinant (gradient transversal first second : Vector3 Rational)
    (regular : gradient.dot transversal ≠ 0) (axisRegular : gradient.s ≠ 0) :
    (gram gradient transversal first second).determinant =
      (graphJacobian gradient transversal first second).determinant ^ 2 *
        (Graph.gram (Graph.slope gradient)).determinant := by
  rw [gram_graph_pullback _ _ _ _ regular axisRegular, Gram.pullback_determinant, pow_two]

end Purelib.Geometry.Surfaces.Implicit.Transversal
