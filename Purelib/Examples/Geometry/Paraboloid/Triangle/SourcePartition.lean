module

public import Purelib.Examples.Geometry.Paraboloid.Triangle.SourceArea
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Location
import Purelib.Tactic.Ring

/-! # The retained physical half-cells and boundary strips of the original paraboloid -/

namespace Purelib.Examples.Geometry.Paraboloid.Triangle

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces
open Purelib.Geometry.Surfaces.Implicit
open GaussMap.Census (Named)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Rational.Box.CoordinateMap
open Purelib.Geometry.Rational.Box.Boundary.Strip (BoundaryStripSide)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Plane.Point
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {name : GaussMap.NamedPreimage interiorEquations interiorBox}

private theorem affine_inverseParameter (p : Point Rational) :
    Affine.translationPoint 0 0
      (Vector.transform (⟨-(1 / 2), 0, 0, -(1 / 2)⟩ : Matrix Rational) p) = inverseParameter p := by
  apply Point.ext <;> dsimp only [Affine.translationPoint, Vector.transform, inverseParameter] <;> ring1

/-- The exact inverse half-cell consists of the displayed original projected inverse vertices. -/
public theorem InverseTriangle.contains_inverse {continued : Named.Continuation (interiorCensus name)}
    {cell : RayBox} {upper : Bool} {request : Rational}
    (saved : Named.TriangleRead continued (interiorCensus_leaf name) cell upper request)
    (sameAttempt : name.attempt = interiorAttempt) {point : Point Rational}
    (inside : let q := Named.cellTriangle cell upper; LiesOnTriangle point q.t q.r q.s) :
    LiesOnTriangle (inverseParameter point)
      ⟨saved.points.t.val.t, saved.points.t.val.r⟩
      ⟨saved.points.r.val.t, saved.points.r.val.r⟩
      ⟨saved.points.s.val.t, saved.points.s.val.r⟩ := by
  let q := Named.cellTriangle cell upper
  have directions := projects saved sameAttempt
  have mapped := inside.affine ⟨-(1 / 2), 0, 0, -(1 / 2)⟩ ⟨0, 0⟩
  rw [affine_inverseParameter point, affine_inverseParameter q.t, affine_inverseParameter q.r,
    affine_inverseParameter q.s] at mapped
  rw [directions.1, directions.2.1, directions.2.2]
  exact mapped

set_option genInjectivity false in
/-- An original source point owned by a kept inverse half of one original target grid cell. -/
public structure SourceInterior (continued : Named.Continuation (interiorCensus name))
    (depth : Nat) (request : Rational) (point : Canonical) where
  /-- The exact target rectangle selected by the original dyadic locator. -/
  cell : RayBox
  /-- This original occurrence avoids the displayed boundary strips. -/
  retained : cell ∈ NegativeScale.interiorCells continued.target depth
  /-- The exact selected half and its unchanged diagonal tie-breaking. -/
  upper : Bool
  /-- The actual finite original census readings at all three physical vertices. -/
  triangle : Named.TriangleRead continued (interiorCensus_leaf name) cell upper request
  /-- The given physical parameter lies in this same source half-cell. -/
  inside : LiesOnTriangle ⟨point.re, point.im⟩
    ⟨triangle.points.t.val.t, triangle.points.t.val.r⟩ ⟨triangle.points.r.val.t, triangle.points.r.val.r⟩
    ⟨triangle.points.s.val.t, triangle.points.s.val.r⟩

set_option genInjectivity false in
/-- An original source point owned by a displayed boundary rectangle. -/
public structure SourceBoundary (continued : Named.Continuation (interiorCensus name))
    (depth : Nat) (point : Canonical) where
  /-- The actual original target rectangle whose image bounds this source point. -/
  cell : RayBox
  /-- The exact original grid occurrence touches an original outside side. -/
  outside : cell ∈ NegativeScale.boundaryCells continued.target depth
  /-- The original source point lies in the same actual transformed rectangle. -/
  inside : (NegativeScale.box cell (1 / 2) (by decide +kernel)).Contains point
  /-- The whole cell is paid by the original boundary strip with its depth-dependent width. -/
  side : BoundaryStripSide (sourceParent continued) (NegativeScale.stripWidth continued.target depth (1 / 2)) point

/-- The geometric partition keeps the original interior inverse halves and the original boundary strips. -/
public def locateSource (continued : Named.Continuation (interiorCensus name))
    (sameAttempt : name.attempt = interiorAttempt) (depth : Nat) (request : Rational) (point : Canonical)
    (inside : (sourceParent continued).Contains point) :
    SourceInterior continued depth request point ⊕ SourceBoundary continued depth point := by
  let factor : Rational := 1 / 2
  have positive : 0 < factor := by decide +kernel
  let found := NegativeScale.locateInteriorOrBoundary continued.target depth factor positive point inside
  cases found with
  | inl original =>
    let cell := original.val
    have owned := NegativeScale.interiorCells_mem original.property.1
    have fits := PreparedBoxPartitions.cells_refine depth continued.target owned
    have proper := PreparedBoxPartitions.cells_proper depth continued.target_proper owned
    let inverse := NegativeScale.point factor⁻¹ point
    let target : Point Rational := ⟨inverse.re, inverse.im⟩
    have roundTrip := NegativeScale.point_inv factor positive point
    have targetInside : cell.Contains ⟨target.x, target.y⟩ :=
      (NegativeScale.contains_iff cell factor positive inverse).mp (roundTrip.symm ▸ original.property.2)
    let piece := Named.locateCellTriangle cell proper target targetInside
    let triangle := Named.TriangleRead.build continued (interiorCensus_leaf name) cell fits piece.val request
    have geometry := InverseTriangle.contains_inverse triangle sameAttempt piece.property
    have projection : inverseParameter target = ⟨point.re, point.im⟩ :=
      congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) roundTrip
    rw [projection] at geometry
    exact .inl ⟨cell, original.property.1, piece.val, triangle, geometry⟩
  | inr original =>
    exact .inr ⟨original.val, original.property.1, original.property.2,
      NegativeScale.toSourceStrip original.property.1 factor positive original.property.2⟩

/-- Distinct original target rectangles have disjoint interiors on the physical source graph. -/
public theorem sourceCells_separated (continued : Named.Continuation (interiorCensus name)) (depth : Nat) :
    ((PreparedBoxPartitions.cells depth continued.target).map fun cell =>
      NegativeScale.box cell (1 / 2) (by decide +kernel)).Pairwise RayBox.InteriorSeparated :=
  NegativeScale.cells_interiorSeparated continued.target depth (1 / 2) (by decide +kernel)

end Purelib.Examples.Geometry.Paraboloid.Triangle
