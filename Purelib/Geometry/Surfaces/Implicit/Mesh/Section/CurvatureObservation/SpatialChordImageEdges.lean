module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChord
public import Purelib.Geometry.Rational.Box.Segment.Position

/-! # Exclude target rectangles from actual enclosed edges of a projected source cell -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings

open GaussMap (originalNormal)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
variable {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
variable {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
variable {original : CurvatureObservation seed spatialDepth extraDepth quarter}
variable {row column : Fin original.cells.length} {depth : Nat}

/-- Read the actual corner normal through the retained source cell's original dominant chart. -/
@[expose] public def projectedPoint (corners : CornerCrossings original row column depth)
    (image : ProjectiveImage original row column) (slot : Fin 4) : Canonical :=
  let projected := image.chart.read (originalNormal original.first (corners.get slot).point)
  ⟨projected.x, projected.y⟩

/-- Each original corner projection lies in the verified whole-image enclosure at a sufficient depth. -/
public theorem projectedPoint_inside (corners : CornerCrossings original row column depth)
    (image : ProjectiveImage original row column) (positive : 0 < image.pivotFloor) (enough : spatialDepth ≤ depth)
    (slot : Fin 4) : (image.imageBox positive).Contains (corners.projectedPoint image slot) :=
  image.contains positive (cornerParameter_inside (original.parameterBox row column) slot) (corners.get slot) enough

/-- A strict target gap of the actual whole-image enclosure excludes the complete projected corner edge. -/
public theorem projectedEdge_excludes (corners : CornerCrossings original row column depth)
    (image : ProjectiveImage original row column) (positive : 0 < image.pivotFloor) (enough : spatialDepth ≤ depth)
    (slot : Fin 4) {target : Box} (separate : (image.imageBox positive).Separated target)
    {query : Canonical} (position : DiagonalCrossing.SegmentPosition query (corners.projectedPoint image slot)
      (corners.projectedPoint image (next slot))) : ¬ target.Contains query :=
  separate.excludes_segment (corners.projectedPoint_inside image positive enough slot)
    (corners.projectedPoint_inside image positive enough (next slot)) position

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings
