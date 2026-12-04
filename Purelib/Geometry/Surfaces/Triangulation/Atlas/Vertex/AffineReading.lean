module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex
public import Purelib.Geometry.Plane.Metric.Turning.CornerPullback
public import Purelib.Topology.Polygon.Stokes
import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.Data.List.Rat.Sum

/-! # Same-clock affine readings of the original atlas vertex sectors -/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.Column

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Topology.Polygon
open Purelib.Geometry.Triangles
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod
open Purelib.Topology.Surface.Triangulation renaming Corner → Occurrence
open Purelib.Topology.Surface.Triangulation (LinkOrder)

universe u

variable {Ambient : Type u} {vertexCount faceCount : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount}
  {points : Occurrence owner → Point Rational}
  {vertices : Fin vertexCount → Ambient}
  {commonPoints : Purelib.Data.Vector (Point Rational) vertexCount}
  {commonPosition : Fin vertexCount → Point Rational → Ambient}
  {maps : Occurrence owner → RationalMap} {expressions : ∀ corner, RationalMap.Expressions (maps corner)}
  {mapAdmitted : ∀ corner : Occurrence owner, (expressions corner).Admitted
    (points corner)}
  {mapData : ∀ corner : Occurrence owner, RationalMap.Differential (expressions corner)
    (points corner) (mapAdmitted corner)}
  {metrics : Fin vertexCount → Field} {nativeMetrics : Occurrence owner → Field}
  {sourceAdmitted : ∀ corner : Occurrence owner, (nativeMetrics corner).Admitted
    (points corner)}
  {sourceData : ∀ corner : Occurrence owner, Field.Differential (nativeMetrics corner)
    (points corner) (sourceAdmitted corner)}
  {commonAdmitted : ∀ vertex, (metrics vertex).Admitted (commonPoints vertex)}
  {commonData : ∀ vertex, Field.Differential (metrics vertex) (commonPoints vertex) (commonAdmitted vertex)}
  {native : ∀ corner : Occurrence owner, Metric.Sector (sourceData corner).form}
  (column : Column (points := points) (vertices := vertices) (commonPoints := commonPoints)
    (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
    (commonData := commonData) (native := native))

/-- The original native and common atlas sectors pay a same-clock rational corner error.

This comparison uses the corner's cached pointwise Gram isometry and
both original Jacobian-image rays. The determinant interval covers the
two local metric determinants and the unit normalization.
-/
theorem affineReading_error (code : Fin (faceCount * 3)) (grid clock : Quadrature)
    (domain : Interval.Bounds) (positive : 0 < domain.lower) (unit : domain.Contains 1)
    (sourceInside : domain.Contains (sourceData (Occurrence.ofCode owner code)).form.determinant)
    (targetInside : domain.Contains (commonData (Occurrence.ofCode owner code).vertex).form.determinant) :
    let corner := Occurrence.ofCode owner code
    let source := (sourceData corner).form
    let target := (commonData corner.vertex).form
    let first := (native corner).corner.left
    let last := (native corner).corner.right
    let common := (column.sectors.get code).corner
    Fraction.abs (source.affineCornerReading grid clock first last -
      target.affineCornerReading grid clock common.left common.right) ≤
      ((2 * (1 + domain.upper) * ((1 / 2 : Rational) ^ grid.depth *
          Quadrature.squareScale domain domain.lower)) *
        Fraction.abs (Cell.taggedReading clock.cells (source.affineTurningForm first last))) /
          grid.fullTurnDenominator := by
  let corner := Occurrence.ofCode owner code
  let source := (sourceData corner).form
  let target := (commonData corner.vertex).form
  let jacobian := (mapData corner).jacobian
  let change := column.changes.get code
  have same : source = target.pullback jacobian :=
    Gram.eq_of_matrix_eq _ _ (change.matrix_eq.trans (congrArg Gram.matrix change.pullback_eq))
  have orientation : 0 < jacobian.determinant := change.factor_eq ▸ change.positive
  dsimp only
  rewrite [column.left_ray code, column.right_ray code]
  exact source.affineCornerReading_pullback_error target jacobian same orientation grid clock domain
    positive unit sourceInside targetInside (native corner).corner.left (native corner).corner.right

/-- The paired affine readings along an actual ordered link pay the sum of their local errors.

The fold uses the original corner codes in their supplied order. Each
corner keeps one shared source/target clock, and its own actual Jacobian
can have an independent determinant.
-/
theorem affineReadings_error (order : LinkOrder owner) (grid : Quadrature)
    (clock : Fin (faceCount * 3) → Quadrature) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (unit : domain.Contains 1)
    (sourceInside : ∀ code ∈ order.corners.map Occurrence.code,
      domain.Contains (sourceData (Occurrence.ofCode owner code)).form.determinant)
    (targetInside : ∀ code ∈ order.corners.map Occurrence.code,
      domain.Contains (commonData (Occurrence.ofCode owner code).vertex).form.determinant) :
    let codes := order.corners.map Occurrence.code
    let source := fun code =>
      let corner := Occurrence.ofCode owner code
      (sourceData corner).form.affineCornerReading grid (clock code)
        (native corner).corner.left (native corner).corner.right
    let target := fun code =>
      let corner := Occurrence.ofCode owner code
      let common := (column.sectors.get code).corner
      (commonData corner.vertex).form.affineCornerReading grid (clock code) common.left common.right
    let error := fun code =>
      let corner := Occurrence.ofCode owner code
      let ray := (native corner).corner
      ((2 * (1 + domain.upper) * ((1 / 2 : Rational) ^ grid.depth *
          Quadrature.squareScale domain domain.lower)) *
        Fraction.abs (Cell.taggedReading (clock code).cells
          ((sourceData corner).form.affineTurningForm ray.left ray.right))) / grid.fullTurnDenominator
    Fraction.abs ((codes.map source).sum - (codes.map target).sum) ≤ (codes.map error).sum :=
  Purelib.Data.List.Rat.sum_sub_le _ _ _ (order.corners.map Occurrence.code) (fun code member =>
    column.affineReading_error code grid (clock code) domain positive unit
      (sourceInside code member) (targetInside code member))

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.Column
