module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordEdges
public import Purelib.Geometry.Triangles.BoxRefinement.LineCuts.RectangleCover
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.Ring

/-! # Checked target coverage from the actual original projected fan triangles -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings

open GaussMap (projectiveCoordinates normalChordArea normalChord chordDeterminant slope_eq_neg_projective)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Triangles.SignedArea (triangleDoubleSignedArea)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
variable {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
variable {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
variable {original : CurvatureObservation seed spatialDepth extraDepth quarter}
variable {row column : Fin original.cells.length} {depth : Nat}

/-- The exact projected midpoint and the two unchanged next corners of an original radial fan triangle. -/
@[expose] public def projectedTriangle (corners : CornerCrossings original row column depth)
    (slot : Fin 4) : CoordinateTriangle :=
  let center := projectiveCoordinates (PolynomialJet.gradient original.first 2 (anchorPoint original row column))
  let start := corners.ray slot
  let finish := corners.ray (next slot)
  ⟨⟨center.x, center.y⟩, ⟨start.x, start.y⟩, ⟨finish.x, finish.y⟩⟩

/-- The signed source fan area is exactly the sum of the original projected triangle areas. -/
public theorem projectedArea_eq_triangleSum (corners : CornerCrossings original row column depth) :
    corners.projectedArea = sumFin (fun slot : Fin 4 =>
      let face := corners.projectedTriangle slot
      triangleDoubleSignedArea (Chain.point face.first) (Chain.point face.second) (Chain.point face.third)) := by
  rw [corners.projectedArea_eq]
  apply sumFin_congr
  intro slot
  let anchor := anchorPoint original row column
  let center := projectiveCoordinates (PolynomialJet.gradient original.first 2 anchor)
  let a := projectiveCoordinates (PolynomialJet.gradient original.first 2 (corners.get slot).point)
  let b := projectiveCoordinates (PolynomialJet.gradient original.first 2 (corners.get (next slot)).point)
  dsimp only [projectedTriangle, normalChordArea, normalChord]
  rw [corners.ray_eq_crossing slot, corners.ray_eq_crossing (next slot),
    slope_eq_neg_projective, slope_eq_neg_projective, slope_eq_neg_projective]
  change chordDeterminant ⟨-a.x - -center.x, -a.y - -center.y⟩
    ⟨-b.x - -center.x, -b.y - -center.y⟩ =
      triangleDoubleSignedArea center a b
  dsimp only [chordDeterminant, triangleDoubleSignedArea, Point.Determinant.positionDeterminant]
  ring1

/-- The spoke shared by two consecutive original fan triangles reads in both directions. -/
public theorem projectedSpokes_reverse (corners : CornerCrossings original row column depth) (slot : Fin 4) :
    coordinateSide (corners.projectedTriangle slot) 2 =
      (coordinateSide (corners.projectedTriangle (next slot)) 0).swap := rfl

/-- The two original triangle sides across a horizontal radial-cell seam have opposite endpoints. -/
public theorem horizontal_projectedSides_reverse (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (adjacent : row.val + 1 < original.cells.length) (depth : Nat) :
    let nextRow : Fin original.cells.length := ⟨row.val + 1, adjacent⟩
    coordinateSide ((build original row column depth).projectedTriangle 1) 1 =
      (coordinateSide ((build original nextRow column depth).projectedTriangle 3) 1).swap := by
  obtain ⟨first, last⟩ := horizontal_projectedRays_reverse original row column adjacent depth
  dsimp only [projectedTriangle, coordinateSide, next, Fin.cases]
  apply Prod.ext
  · exact congrArg (fun p : Point Rational => (⟨p.x, p.y⟩ : Canonical)) first
  · exact congrArg (fun p : Point Rational => (⟨p.x, p.y⟩ : Canonical)) last

/-- The two original triangle sides across a vertical radial-cell seam have opposite endpoints. -/
public theorem vertical_projectedSides_reverse (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (adjacent : column.val + 1 < original.cells.length) (depth : Nat) :
    let nextColumn : Fin original.cells.length := ⟨column.val + 1, adjacent⟩
    coordinateSide ((build original row column depth).projectedTriangle 2) 1 =
      (coordinateSide ((build original row nextColumn depth).projectedTriangle 0) 1).swap := by
  obtain ⟨first, last⟩ := vertical_projectedRays_reverse original row column adjacent depth
  dsimp only [projectedTriangle, coordinateSide, next, Fin.cases]
  apply Prod.ext
  · exact congrArg (fun p : Point Rational => (⟨p.x, p.y⟩ : Canonical)) first
  · exact congrArg (fun p : Point Rational => (⟨p.x, p.y⟩ : Canonical)) last

/-- Check the exact whole target rectangle against the four actual projected fan occurrences. -/
public def inspectTargetCover (corners : CornerCrossings original row column depth) (target : Box) :
    RectangleCover.Scans corners.projectedTriangle target :=
  RectangleCover.inspect corners.projectedTriangle target

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings
