module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Tangent
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Corner

import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.Polynomial.Clearance.Pair.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Polynomial.Bounds.Horner
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
public import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
public import Purelib.RationalFunctions.Multivariate.Composition.Guarded
public import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
public import Purelib.Topology.Surface.Triangulation.Edge
import Purelib.Geometry.Rational.Affine
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
namespace Jacobian.Boundary

open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Traces.Sources.Chords.Anchors
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Bounds (Horner)

/-- The original side0 coordinate cache is retained, and the other three rows read their physical tangent caches. -/
public abbrev sideCoordinates (side : Fin 4) : VectorData (Sparse Rational 2) 2 :=
  Fin.cases (Jacobian.contractions.get 0).coordinates
    (fun index => (Tangent.contractions.get index.succ).coordinates) side

/-- The same side selection reads each original horizontal Horner bank. -/
public abbrev sideHorizontal (side : Fin 4) : Horner :=
  Fin.cases (Jacobian.contractions.get 0).horizontalBounds
    (fun index => (Tangent.contractions.get index.succ).horizontalBounds) side

/-- The same side selection reads each original vertical Horner bank. -/
public abbrev sideVertical (side : Fin 4) : Horner :=
  Fin.cases (Jacobian.contractions.get 0).verticalBounds
    (fun index => (Tangent.contractions.get index.succ).verticalBounds) side

/-- The original physical-side preparation family preserves its exact coordinate, Horner and floor indices. -/
public abbrev SidePrepared (side : Fin 4) :=
  {actual : Grid.Prepared Box.unit (sideCoordinates side 0) (sideCoordinates side 1)
    (sideHorizontal side) (sideVertical side) Jacobian.floor // Grid.CanonicalVertices actual}

/-- Read the complete existing original side preparations, including the already retained side0 tuple. -/
@[expose] public def sidePrepared (side : Fin 4) : SidePrepared side :=
  Fin.cases (motive := SidePrepared) (Jacobian.prepared.get 0)
    (fun index => Tangent.prepared.get index.succ) side

/-- The exact physical-side grid view retains its original preparation as parent. -/
public abbrev sideGrid (side : Fin 4) := (sidePrepared side).val

/-- Fill only the three missing physical-side grids; the original side0 filling is adopted unchanged. -/
@[expose] public def sideFillings : DependentVector (fun side : Fin 4 => Grid.Filled (sideGrid side)) :=
  .ofFn fun side => Fin.cases (motive := fun side => Grid.Filled (sideGrid side))
    (Cycle.fillings.get 0) (fun index => Grid.fill (sideGrid index.succ) ⟨by decide, by decide⟩) side

/-- The original first physical-side filling is the same complete already materialized cache. -/
private theorem side0_filling : sideFillings.get 0 = Cycle.fillings.get 0 := by
  dsimp only [sideFillings]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Every true physical corner keeps its own original prepared Jacobian-domain grid. -/
public abbrev cornerGrid (side : Fin 4) := (Corner.prepared.get side).val

/-- Fill the four genuinely missing original variable-ray corner grids once. -/
@[expose] public def cornerFillings : DependentVector (fun side : Fin 4 => Grid.Filled (cornerGrid side)) :=
  .ofFn fun side => Grid.fill (cornerGrid side) ⟨by decide, by decide⟩

/-- Retain only the missing physical-side decompositions, adopting the same original side0 decomposition. -/
@[expose] public def sideDecompositions : DependentVector (fun side : Fin 4 =>
    PreparedBoxPartitions.SideDecomposition (sideGrid side).actualDepth) :=
  .ofFn fun side => Fin.cases
    (motive := fun side => PreparedBoxPartitions.SideDecomposition (sideGrid side).actualDepth)
    (Cycle.decompositions.get 0)
    (fun index => PreparedBoxPartitions.decomposeSides (sideGrid index.succ).actualDepth) side

/-- Every retained physical-side decomposition has its actual original grid parent. -/
public theorem side_decomposed (side : Fin 4) : sideDecompositions.get side =
    PreparedBoxPartitions.decomposeSides (sideGrid side).actualDepth := by
  refine Fin.cases ?_ (fun index => ?_) side
  · dsimp only [sideDecompositions]
    rewrite [DependentVector.ofFn_get]
    exact Cycle.decomposition_original 0
  · dsimp only [sideDecompositions]
    rewrite [DependentVector.ofFn_get]
    rfl

/-- Materialize the four missing corner decompositions once from their original prepared grid parents. -/
@[expose] public def cornerDecompositions : DependentVector (fun side : Fin 4 =>
    PreparedBoxPartitions.SideDecomposition (cornerGrid side).actualDepth) :=
  .ofFn fun side => PreparedBoxPartitions.decomposeSides (cornerGrid side).actualDepth

/-- The corner decomposition is the same original constructor on the retained parent. -/
public theorem corner_decomposed (side : Fin 4) : cornerDecompositions.get side =
    PreparedBoxPartitions.decomposeSides (cornerGrid side).actualDepth := DependentVector.ofFn_get _ side

/-- Retain the same original side0 code words and construct only the other physical-side code banks. -/
@[expose] public def sideCodes : DependentVector (fun side : Fin 4 =>
    VectorData (List (Fin (sideGrid side).leaves.length)) 4) :=
  .ofFn fun side => Fin.cases
    (motive := fun side => VectorData (List (Fin (sideGrid side).leaves.length)) 4)
    (Cycle.codes.get 0)
    (fun index => Grid.sideIndices (sideGrid index.succ) (sideDecompositions.get index.succ)) side

/-- The physical-side code bank uses its exact cached decomposition and original grid. -/
public theorem side_codes_original (side : Fin 4) : sideCodes.get side =
    Grid.sideIndices (sideGrid side) (sideDecompositions.get side) := by
  refine Fin.cases ?_ (fun index => ?_) side
  · dsimp only [sideCodes]
    rewrite [DependentVector.ofFn_get]
    exact (Cycle.codes_original 0).trans
      (congrArg (Grid.sideIndices (sideGrid 0)) (by
        dsimp only [sideDecompositions]
        rewrite [DependentVector.ofFn_get]
        rfl))
  · dsimp only [sideCodes]
    rewrite [DependentVector.ofFn_get]
    rfl

/-- Construct only the missing corner code banks using their same retained decompositions. -/
@[expose] public def cornerCodes : DependentVector (fun side : Fin 4 =>
    VectorData (List (Fin (cornerGrid side).leaves.length)) 4) :=
  .ofFn fun side => Grid.sideIndices (cornerGrid side) (cornerDecompositions.get side)

/-- Each original corner code bank retains its literal grid/decomposition constructor. -/
public theorem corner_codes_original (side : Fin 4) : cornerCodes.get side =
    Grid.sideIndices (cornerGrid side) (cornerDecompositions.get side) := DependentVector.ofFn_get _ side

/-- Every physical-side code is the original ordered boundary word of its actual grid. -/
public theorem side_code_boundary (side boundary : Fin 4) :
    sideCodes.get side boundary = Grid.boundaryIndices (sideGrid side) boundary :=
  (congrArg (fun actual : VectorData (List (Fin (sideGrid side).leaves.length)) 4 => actual boundary)
    (side_codes_original side)).trans
      (Grid.sideIndices_original (sideGrid side) (sideDecompositions.get side) (side_decomposed side) boundary)

/-- Every corner code is the same original ordered boundary word at its actual leaf bound. -/
public theorem corner_code_boundary (side boundary : Fin 4) :
    cornerCodes.get side boundary = Grid.boundaryIndices (cornerGrid side) boundary :=
  (congrArg (fun actual : VectorData (List (Fin (cornerGrid side).leaves.length)) 4 => actual boundary)
    (corner_codes_original side)).trans
      (Grid.sideIndices_original (cornerGrid side) (cornerDecompositions.get side)
        (corner_decomposed side) boundary)

/-- Each side slot word retains the exact boundary length of its supplied original filling. -/
public abbrev SideWords (side : Fin 4) : Type :=
  VectorData (List (Fin (sideFillings.get side).realization.mesh.triangulation.boundary.length)) 4

/-- The side incidence proposition concerns the same original filling, grid code and bounded slot word. -/
@[expose] public def SideSelection (side boundary : Fin 4) (actual : SideWords side) : Prop :=
  List.Forall₂ (fun code slot =>
    (sideFillings.get side).realization.incidence.slot
      (Grid.boundaryCorner (sideGrid side) (sideFillings.get side).realization.mesh code boundary) = .boundary slot)
    (sideCodes.get side boundary) (actual boundary)

/-- Select the original side0 slot bank or construct the genuinely missing physical-side slots. -/
@[expose] public def sideSlotAt (side : Fin 4) : SideWords side :=
  Fin.cases (motive := SideWords) (Cycle.slots.get 0)
    (fun index => Grid.boundarySlots (sideGrid index.succ) (sideFillings.get index.succ).realization.mesh
      (sideFillings.get index.succ).realization.incidence ⟨by decide, by decide⟩
      (sidePrepared index.succ).property (sideCodes.get index.succ) (side_code_boundary index.succ)) side

/-- Retain all four complete original physical-side slot banks once in the same indexed container. -/
@[expose] public def sideSlots : DependentVector SideWords := .ofFn sideSlotAt

/-- The stored side-slot row reads its complete original selected cache. -/
public theorem side_slot_original (side : Fin 4) : sideSlots.get side = sideSlotAt side :=
  DependentVector.ofFn_get sideSlotAt side

/-- The retained original side0 bank and every genuinely new branch have checked boundary incidence. -/
private theorem side_slot_selected (side boundary : Fin 4) :
    SideSelection side boundary (sideSlotAt side) := by
  refine Fin.cases ?_ (fun index => ?_) side
  · exact Cycle.slots_selected 0 boundary
  · exact Grid.boundarySlots_retained (sideGrid index.succ) (sideFillings.get index.succ).realization.mesh
      (sideFillings.get index.succ).realization.incidence ⟨by decide, by decide⟩
      (sidePrepared index.succ).property (sideCodes.get index.succ) (side_code_boundary index.succ) boundary

/-- Every retained physical-side code/slot occurrence has its actual checked original incidence. -/
public theorem side_selected (side boundary : Fin 4) : SideSelection side boundary (sideSlots.get side) :=
  Eq.mpr (congrArg (SideSelection side boundary) (side_slot_original side))
    (side_slot_selected side boundary)

/-- Each corner slot word retains the boundary index of its same original filling. -/
public abbrev CornerWords (side : Fin 4) : Type :=
  VectorData (List (Fin (cornerFillings.get side).realization.mesh.triangulation.boundary.length)) 4

/-- The corner incidence proposition retains its actual grid, filling, code and bounded slot parents. -/
@[expose] public def CornerSelection (side boundary : Fin 4) (actual : CornerWords side) : Prop :=
  List.Forall₂ (fun code slot =>
    (cornerFillings.get side).realization.incidence.slot
      (Grid.boundaryCorner (cornerGrid side) (cornerFillings.get side).realization.mesh code boundary) = .boundary slot)
    (cornerCodes.get side boundary) (actual boundary)

/-- Compute the four genuinely missing corner slot banks once from their retained original fillings. -/
@[expose] public def cornerSlots : DependentVector CornerWords :=
  .ofFn fun side => Grid.boundarySlots (cornerGrid side) (cornerFillings.get side).realization.mesh
    (cornerFillings.get side).realization.incidence ⟨by decide, by decide⟩
    (Corner.prepared.get side).property (cornerCodes.get side) (corner_code_boundary side)

/-- The same corner-slot bank keeps its original constructor and all supplied incidence parents. -/
public theorem corner_slots_original (side : Fin 4) : cornerSlots.get side =
    Grid.boundarySlots (cornerGrid side) (cornerFillings.get side).realization.mesh
      (cornerFillings.get side).realization.incidence ⟨by decide, by decide⟩
      (Corner.prepared.get side).property (cornerCodes.get side) (corner_code_boundary side) :=
  DependentVector.ofFn_get _ side

/-- The retained corner code/slot bank has its actual checked original boundary incidence. -/
public theorem corner_selected (side boundary : Fin 4) :
    CornerSelection side boundary (cornerSlots.get side) := by
  have retained : CornerSelection side boundary
      (Grid.boundarySlots (cornerGrid side) (cornerFillings.get side).realization.mesh
        (cornerFillings.get side).realization.incidence ⟨by decide, by decide⟩
        (Corner.prepared.get side).property (cornerCodes.get side) (corner_code_boundary side)) :=
    Grid.boundarySlots_retained (cornerGrid side) (cornerFillings.get side).realization.mesh
      (cornerFillings.get side).realization.incidence ⟨by decide, by decide⟩
      (Corner.prepared.get side).property (cornerCodes.get side) (corner_code_boundary side) boundary
  exact Eq.mpr (congrArg (CornerSelection side boundary) (corner_slots_original side)) retained

/-- Retain the actual base Jacobian once for all four independent reference corners. -/
@[expose] public def baseMatrix : Matrix2 Rational :=
  Matrix2.RationalFunctions.eval (Point.environment (⟨0, 0⟩ : Point Rational)) slopeExpressions.jacobian

/-- The genuine retained base Jacobian is diagonal with entries one and two, rather than the identity. -/
public theorem base_matrix_value : baseMatrix = (⟨1, 0, 0, 2⟩ : Matrix2 Rational) :=
  (Jacobian.jacobian_value ⟨0, 0⟩).trans (by apply Matrix2.ext <;> decide)

/-- Materialize the four actual base-Jacobian images of the original physical side differentials once. -/
@[expose] public def referenceRays : VectorData Canonical 4 := vectorOfFn fun side =>
  let actual := Point.Vector.transform baseMatrix (sourceVelocities.get side)
  ⟨actual.x, actual.y⟩

/-- Each retained reference ray reads the same evaluated matrix and original physical differential. -/
public theorem reference_ray (side : Fin 4) : referenceRays.get side =
    let actual := Point.Vector.transform baseMatrix (sourceVelocities.get side)
    (⟨actual.x, actual.y⟩ : Canonical) := vectorOfFn_apply _ side

/-- Actual base-Jacobian images of consecutive physical differentials remain genuinely noncollinear. -/
public theorem reference_noncollinear (side : Fin 4) :
    (referenceRays.get side).re * (referenceRays.get (Sewing.following side)).im -
      (referenceRays.get side).im * (referenceRays.get (Sewing.following side)).re ≠ 0 := by
  rewrite [reference_ray, reference_ray, base_matrix_value]
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- Construct only the missing independent affine reference edges from the same saved base rays. -/
@[expose] public def referenceEdges : VectorData PolynomialEdge 4 := vectorOfFn fun side =>
  Dense.Gaussian.Path.Segment.segment coordinatePolynomial
    (referenceRays.get side) (referenceRays.get (Sewing.following side))

/-- Each independent reference edge retains its exact original affine segment constructor. -/
public theorem reference_original (side : Fin 4) : referenceEdges.get side =
    Dense.Gaussian.Path.Segment.segment coordinatePolynomial
      (referenceRays.get side) (referenceRays.get (Sewing.following side)) := vectorOfFn_apply _ side

/-- Independently scan each genuinely nonzero reference edge once without a proposed turn or count. -/
@[expose]
public def referenceScans : DependentVector (fun side => Comparison (referenceEdges.get side) (1 : Rational)) :=
  .ofFn fun side => Comparison.ofSegmentEdge (by decide) (referenceEdges.get side)
    (referenceRays.get side) (referenceRays.get (Sewing.following side))
    (reference_original side) (reference_noncollinear side)

/-- Both original affine reference parameters remain the genuine unit interval endpoints. -/
public theorem reference_unit (side : Fin 4) :
    (referenceEdges.get side).start = 0 ∧ (referenceEdges.get side).stop = 1 := by
  rewrite [reference_original]
  exact Dense.Gaussian.Path.Segment.coordinate_parameters _ _

/-- The retained independent reference interval reads its actual original affine endpoints. -/
public theorem reference_interval (side : Fin 4) : (referenceScans.get side).interval = ⟨0, 1, by decide⟩ :=
  Traces.Sources.interval_original (referenceScans.get side).interval.valid
    ((referenceScans.get side).start_eq.trans (reference_unit side).1)
    ((referenceScans.get side).stop_eq.trans (reference_unit side).2)

/-- The original corner field pays a strictly positive affine-ray image floor. -/
public theorem corner_floor_positive (side : Fin 4) : 0 < Corner.floor side :=
  Grid.Jacobian.floor_positive 1 4
    (Point.Vector.affineNormSqFloor (sourceVelocities.get side)
      (sourceVelocities.get (Sewing.following side))) Jacobian.ceiling
    (by decide) (by decide)
    (Point.Vector.affineNormSqFloor_pos _ _ (Corner.noncollinear side)) Jacobian.ceiling_positive

/-- The same genuine chart, ray and denominator bounds give the entire original corner image floor. -/
public theorem corner_image_floor (side : Fin 4) : Grid.ImageFloor
    ((Corner.fields.get side).coordinates 0) ((Corner.fields.get side).coordinates 1)
    Box.unit (Corner.floor side) :=
  Grid.Jacobian.Corner.image_floor slopeExpressions Box.unit (⟨0, 0⟩ : Canonical) (finishes.get side)
    (sourceVelocities.get side) (sourceVelocities.get (Sewing.following side))
    (by decide) (finishes_inside side) (Corner.noncollinear side)
    (Corner.fields.get side).points (Corner.fields.get side).vectors (Corner.fields.get side).result
    (Corner.fields.get side).points_original (Corner.fields.get side).vectors_original
    (Corner.fields.get side).result_original (Corner.fields.get side).source
    (Corner.fields.get side).coordinates (Corner.fields.get side).coordinates_original
    1 4 Jacobian.ceiling (by decide) (by decide) Jacobian.ceiling_positive Jacobian.bounds
    (fun parameters _ => Corner.denominator_squared side parameters)

/-- Construct each missing raw base-side restriction from its same original corner coordinate caches. -/
@[expose] public def cornerRawEdges : VectorData PolynomialEdge 4 := vectorOfFn fun side =>
  Grid.segment ((Corner.fields.get side).coordinates 0) ((Corner.fields.get side).coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩

/-- The raw corner edge retains its original full coordinate restriction constructor. -/
public theorem corner_raw_original (side : Fin 4) : cornerRawEdges.get side =
    Grid.segment ((Corner.fields.get side).coordinates 0) ((Corner.fields.get side).coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩ :=
  vectorOfFn_apply _ side

/-- The same raw corner restriction has genuine unit source parameters. -/
private theorem corner_raw_unit (side : Fin 4) :
    (cornerRawEdges.get side).start = 0 ∧ (cornerRawEdges.get side).stop = 1 := by
  rewrite [corner_raw_original]
  exact Grid.segment_unit _ _ _ _

/-- Every original raw corner restriction has a true proper source interval. -/
public theorem corner_raw_proper (side : Fin 4) :
    (cornerRawEdges.get side).start < (cornerRawEdges.get side).stop := by
  rewrite [(corner_raw_unit side).1, (corner_raw_unit side).2]
  decide

/-- The actual original uniform corner floor certifies the same raw restriction without a count premise. -/
public def cornerRawClearance (side : Fin 4) : Certificate (cornerRawEdges.get side).realPart
    (cornerRawEdges.get side).imagPart
    ⟨(cornerRawEdges.get side).start, (cornerRawEdges.get side).stop, (corner_raw_proper side).le⟩ :=
  Grid.segment_clearance ((Corner.fields.get side).coordinates 0) ((Corner.fields.get side).coordinates 1)
    Box.unit ⟨0, 0⟩ ⟨0, 1⟩ (cornerRawEdges.get side) (corner_raw_original side)
    (corner_raw_proper side) (by decide) (by decide) (Corner.floor side)
    (corner_floor_positive side) (corner_image_floor side)

/-- Independently scan all four genuinely missing raw corner restrictions once from their true clearance. -/
@[expose]
public def cornerRawScans : DependentVector (fun side => Comparison (cornerRawEdges.get side) (1 : Rational)) :=
  .ofFn fun side => Comparison.ofClearance (cornerRawEdges.get side) (by decide)
    (corner_raw_proper side) (cornerRawClearance side)

/-- The same raw corner scan retains the original true unit source interval. -/
private theorem corner_raw_interval (side : Fin 4) : (cornerRawScans.get side).interval = ⟨0, 1, by decide⟩ :=
  Traces.Sources.interval_original (cornerRawScans.get side).interval.valid
    ((cornerRawScans.get side).start_eq.trans (corner_raw_unit side).1)
    ((cornerRawScans.get side).stop_eq.trans (corner_raw_unit side).2)

/-- The independently scanned reference has its actual entire affine base-Jacobian value. -/
public theorem reference_value (side : Fin 4) (time : Rational) :
    Path.value (referenceEdges.get side) (1 : Rational) time =
      let first := Point.Vector.transform baseMatrix (sourceVelocities.get side)
      let last := Point.Vector.transform baseMatrix (sourceVelocities.get (Sewing.following side))
      ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ := by
  rewrite [reference_original, Comparison.segment_value, reference_ray, reference_ray]
  rfl

/-- True corner clearing geometry identifies the full original raw and independently scanned base-Jacobian readings.

The actual nonidentity matrix, original coordinate restriction and entire
affine reference value supply the correspondence. Both independent scans,
axis endpoints, complete lifts and raw factor-four normalization remain
retained; no desired turn, crossing count or Euler relation is supplied.
-/
public theorem corner_base_readings (side : Fin 4) :
    (cornerRawScans.get side).traversal.initial.direction = (referenceScans.get side).traversal.initial.direction ∧
      (cornerRawScans.get side).traversal.terminal.direction = (referenceScans.get side).traversal.terminal.direction ∧
      (cornerRawScans.get side).traversal.turn = (referenceScans.get side).traversal.turn ∧
      (cornerRawScans.get side).traversal.crossings = (referenceScans.get side).traversal.crossings ∧
      (cornerRawEdges.get side).doubledWinding = (referenceEdges.get side).doubledWinding :=
  (Corner.fields.get side).base_readings baseMatrix rfl (slope_defined ⟨0, 0⟩)
    (cornerRawScans.get side) (referenceScans.get side) (corner_raw_original side)
    ((reference_interval side).trans (corner_raw_interval side).symm) (reference_value side)

open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Reversal)

/-- Assemble a four-side comparison bank from four abstract edges, scans and boundary equations. -/
private def mkWholeSides (cx cy : Sparse Rational 2)
    (e0 e1 e2 e3 : PolynomialEdge)
    (s0 : Comparison e0 (1 : Rational)) (s1 : Comparison e1 (1 : Rational))
    (s2 : Comparison e2 (1 : Rational)) (s3 : Comparison e3 (1 : Rational))
    (back : Reversal e3.reverse (1 : Rational)) (backEq : back = Reversal.ofComparison s3)
    (h0 : e0 = Grid.segment cx cy ⟨0, 0⟩ ⟨1, 0⟩)
    (h1 : e1 = Grid.segment cx cy ⟨1, 0⟩ ⟨1, 1⟩)
    (h2 : e2 = Grid.segment cx cy ⟨1, 1⟩ ⟨0, 1⟩)
    (h3 : e3 = Grid.segment cx cy ⟨0, 0⟩ ⟨0, 1⟩) :
    Grid.WholeSides cx cy Box.unit :=
  let edges : VectorData PolynomialEdge 4 := .cons e0 (.cons e1 (.cons e2 (.cons e3 .nil)))
  let scans : DependentVector (fun side : Fin 4 => Comparison (edges side) (1 : Rational)) :=
    .cons s0 (.cons s1 (.cons s2 (.cons s3 .nil)))
  Grid.WholeSides.ofComparisons cx cy Box.unit edges scans back backEq (fun side => by
    have parameters := Grid.WholeSides.unit_parameters
    refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun last => Fin.cases ?_ (fun remaining => ?_) last) rest) side
    · change e0 = Grid.segment _ _ (Grid.WholeSides.start Box.unit (0 : Fin 4))
        (Grid.WholeSides.finish Box.unit (0 : Fin 4))
      rewrite [parameters.1, parameters.2.1]
      exact h0
    · change e1 = Grid.segment _ _ (Grid.WholeSides.start Box.unit (1 : Fin 4))
        (Grid.WholeSides.finish Box.unit (1 : Fin 4))
      rewrite [parameters.2.2.1, parameters.2.2.2.1]
      exact h1
    · change e2 = Grid.segment _ _ (Grid.WholeSides.start Box.unit (2 : Fin 4))
        (Grid.WholeSides.finish Box.unit (2 : Fin 4))
      rewrite [parameters.2.2.2.2.1, parameters.2.2.2.2.2.1]
      exact h2
    · refine Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining
      change e3 = Grid.segment _ _ (Grid.WholeSides.start Box.unit (3 : Fin 4))
        (Grid.WholeSides.finish Box.unit (3 : Fin 4))
      rewrite [parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2]
      exact h3)

/-- Adopt the complete four-side comparison bank already retained by the original first physical grid. -/
public def firstWhole : Grid.WholeSides (sideCoordinates 0 0) (sideCoordinates 0 1) Box.unit :=
  mkWholeSides (sideCoordinates 0 0) (sideCoordinates 0 1)
    (Cycle.firstEdges.get 0) (Jacobian.terminalEdges.get 0) (Cycle.topEdges.get 0) (Cycle.rawEdges.get 0)
    (Cycle.firstScans.get 0) (Jacobian.terminalScans.get 0) (Cycle.topScans.get 0) (Cycle.rawScans.get 0)
    (Cycle.backward.get 0) (Cycle.backward_original 0)
    (Cycle.first_original 0) (Jacobian.terminal_original 0) (Cycle.top_original 0) (Cycle.raw_original 0)

/-- Genuine Jacobian, physical tangent and clearing-square bounds certify each same retained side image. -/
public theorem side_image_floor (side : Fin 4) :
    Grid.ImageFloor (sideCoordinates side 0) (sideCoordinates side 1) Box.unit Jacobian.floor := by
  refine Fin.cases (Jacobian.field_floor 0) (fun index => ?_) side
  exact Grid.Jacobian.image_floor slopeExpressions Box.unit (⟨0, 0⟩ : Canonical)
    (starts.get index.succ) (finishes.get index.succ) (sourceVelocities.get index.succ)
    (by decide) (starts_inside index.succ) (finishes_inside index.succ)
    (Tangent.contractions.get index.succ).direction (Tangent.contractions.get index.succ).points
    (Tangent.contractions.get index.succ).composition.1
    (Tangent.contractions.get index.succ).direction_original (Tangent.contractions.get index.succ).points_original
    (Tangent.contractions.get index.succ).parameterSource (Tangent.contractions.get index.succ).composition.2
    (Tangent.contractions.get index.succ).source (Tangent.contractions.get index.succ).coordinates
    (Tangent.contractions.get index.succ).coordinates_original
    1 4 1 Jacobian.ceiling (by decide) (by decide) (by decide) Jacobian.ceiling_positive
    ((show (1 : Rational) ≤ 1 by decide).trans_eq (Tangent.vector_squared index.succ).symm) Jacobian.bounds
    (fun point _ => Tangent.denominator_squared index.succ point)

/-- Retain the old complete side0 scan tuple and construct only the three missing whole-side banks. -/
@[expose] public def sideWhole : DependentVector (fun side : Fin 4 =>
    Grid.WholeSides (sideCoordinates side 0) (sideCoordinates side 1) Box.unit) :=
  .ofFn fun side => Fin.cases
    (motive := fun side => Grid.WholeSides (sideCoordinates side 0) (sideCoordinates side 1) Box.unit)
    firstWhole (fun index => Grid.WholeSides.prepare (sideCoordinates index.succ 0)
      (sideCoordinates index.succ 1) Box.unit Jacobian.floor Jacobian.floor_positive
      (side_image_floor index.succ)) side

/-- Retain each genuinely missing reversal of the same already computed raw corner scan exactly once. -/
@[expose] public def cornerBackward : DependentVector (fun side : Fin 4 =>
    Reversal (cornerRawEdges.get side).reverse (1 : Rational)) :=
  .ofFn fun side => Reversal.ofComparison (cornerRawScans.get side)

/-- Every retained corner reversal has the same actual supplied raw comparison parent. -/
public theorem corner_backward_original (side : Fin 4) :
    cornerBackward.get side = Reversal.ofComparison (cornerRawScans.get side) := DependentVector.ofFn_get _ side

/-- Complete each corner bank by constructing only the three absent side scans beside its saved raw scan. -/
@[expose] public def cornerWhole : DependentVector (fun side : Fin 4 => Grid.WholeSides
    ((Corner.fields.get side).coordinates 0) ((Corner.fields.get side).coordinates 1) Box.unit) :=
  .ofFn fun side => Grid.WholeSides.ofRaw
    ((Corner.fields.get side).coordinates 0) ((Corner.fields.get side).coordinates 1) Box.unit
    (cornerRawEdges.get side) (by
      have parameters := Grid.WholeSides.unit_parameters
      rewrite [parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2]
      exact corner_raw_original side)
    (cornerRawScans.get side) (cornerBackward.get side) (corner_backward_original side)
    (Corner.floor side) (corner_floor_positive side) (corner_image_floor side)

/-- The original complete first whole-side tuple is reused by the retained physical bank. -/
private theorem side0_whole : sideWhole.get 0 = firstWhole :=
  (DependentVector.ofFn_get _ 0).trans rfl

/-- Every supplied corner raw scan survives the complete whole-side construction, including its cached reversal. -/
public theorem corner_raw_retained (side : Fin 4) :
    (cornerWhole.get side).edges 3 = cornerRawEdges.get side ∧
      HEq ((cornerWhole.get side).comparisons.get 3) (cornerRawScans.get side) ∧
      HEq (cornerWhole.get side).backward (cornerBackward.get side) := by
  dsimp only [cornerWhole]
  rewrite [DependentVector.ofFn_get]
  exact Grid.WholeSides.ofRaw_readback _ _ _ _ _ _ _ _ _ _ _

/-- The side0 view and the other physical rows read the same original physical tangent coordinate cache. -/
public theorem side_coordinates (side : Fin 4) :
    sideCoordinates side = (Tangent.contractions.get side).coordinates := by
  refine Fin.cases ?_ (fun index => rfl) side
  exact (congrArg (fun actual : Grid.Jacobian.Contraction slopeExpressions (⟨0, 0⟩ : Canonical)
    (starts.get 0) (finishes.get 0) Jacobian.axis => actual.coordinates) Tangent.first_contraction).symm

/-- The entire reflected physical-side connector reads the actual retained top image. -/
public theorem side_top_image (side : Fin 4) (time : Rational) :
    Path.value ((sideWhole.get side).edges 2) (1 : Rational) (1 - time) =
      let point := Grid.image ((Tangent.contractions.get side).coordinates 0)
        ((Tangent.contractions.get side).coordinates 1) (⟨time, 1⟩ : Canonical)
      (⟨point.x, point.y⟩ : Pair Rational 1) := by
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [Grid.WholeSides.value, parameters.2.2.2.2.1, parameters.2.2.2.2.2.1,
    Cycle.reflected_top_parameter, side_coordinates side]
  rfl

/-- The entire outgoing corner connector reads its actual retained bottom image. -/
public theorem corner_bottom_image (side : Fin 4) (time : Rational) :
    Path.value ((cornerWhole.get side).edges 0) (1 : Rational) time =
      let point := Grid.image ((Corner.fields.get side).coordinates 0)
        ((Corner.fields.get side).coordinates 1) (⟨time, 0⟩ : Canonical)
      (⟨point.x, point.y⟩ : Pair Rational 1) := by
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [Grid.WholeSides.value, parameters.1, parameters.2.1, Cycle.bottom_parameter]
  rfl

/-- Retain the genuine ratio of the outgoing corner and physical-side clearing squares. -/
@[expose] public def leavingRatio (side : Fin 4) (time : Rational) : Rational :=
  (Corner.fields.get side).source.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 /
    (Tangent.contractions.get side).source.denominator.eval
      (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2

/-- Genuine shared chart geometry derives the full reflected outgoing connector equality with its positive ratio. -/
public theorem leaving_scaled (side : Fin 4) (time : Rational) :
    0 < leavingRatio side time ∧
      Path.value ((cornerWhole.get side).edges 0) (1 : Rational) time =
        Pair.scale (leavingRatio side time)
          (Path.value ((sideWhole.get side).edges 2) (1 : Rational) (1 - time)) := by
  have retained := Corner.leaving_image side time
  refine ⟨retained.1, ?_⟩
  rewrite [corner_bottom_image, side_top_image]
  exact congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) retained.2

/-- The whole incoming physical-side connector reads the same actual bottom image. -/
public theorem side_bottom_image (side : Fin 4) (time : Rational) :
    Path.value ((sideWhole.get side).edges 0) (1 : Rational) time =
      let point := Grid.image ((Tangent.contractions.get side).coordinates 0)
        ((Tangent.contractions.get side).coordinates 1) (⟨time, 0⟩ : Canonical)
      (⟨point.x, point.y⟩ : Pair Rational 1) := by
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [Grid.WholeSides.value, parameters.1, parameters.2.1, Cycle.bottom_parameter,
    side_coordinates side]
  rfl

/-- The complete reflected corner connector reads the actual retained upper image. -/
public theorem corner_top_image (side : Fin 4) (time : Rational) :
    Path.value ((cornerWhole.get side).edges 2) (1 : Rational) (1 - time) =
      let point := Grid.image ((Corner.fields.get side).coordinates 0)
        ((Corner.fields.get side).coordinates 1) (⟨time, 1⟩ : Canonical)
      (⟨point.x, point.y⟩ : Pair Rational 1) := by
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [Grid.WholeSides.value, parameters.2.2.2.2.1, parameters.2.2.2.2.2.1,
    Cycle.reflected_top_parameter]
  rfl

/-- Retain the genuine incoming corner-to-side clearing-square ratio before taking its positive inverse. -/
@[expose] public def enteringRatio (side : Fin 4) (time : Rational) : Rational :=
  (Corner.fields.get side).source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2 /
    (Tangent.contractions.get (Sewing.following side)).source.denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2

/-- Actual incoming incidence derives the full reverse connector correspondence using both original clearing factors. -/
public theorem entering_scaled (side : Fin 4) (time : Rational) :
    0 < 1 / enteringRatio side time ∧
      Path.value ((sideWhole.get (Sewing.following side)).edges 0) (1 : Rational) time =
        Pair.scale (1 / enteringRatio side time)
          (Path.value ((cornerWhole.get side).edges 2) (1 : Rational) (1 - time)) := by
  have retained := Corner.entering_image side time
  have positive : 0 < enteringRatio side time := retained.1
  refine ⟨Field.div_pos_direct (by decide) positive, ?_⟩
  rewrite [side_bottom_image, corner_top_image]
  have actual := congrArg (Point.Vector.scale (1 / enteringRatio side time)) retained.2
  change Point.Vector.scale (1 / enteringRatio side time)
      (Grid.image ((Corner.fields.get side).coordinates 0) ((Corner.fields.get side).coordinates 1) ⟨time, 1⟩) =
    Point.Vector.scale (1 / enteringRatio side time) (Point.Vector.scale (enteringRatio side time)
      (Grid.image ((Tangent.contractions.get (Sewing.following side)).coordinates 0)
        ((Tangent.contractions.get (Sewing.following side)).coordinates 1) ⟨time, 0⟩)) at actual
  rewrite [Point.Vector.scale_scale,
    Fraction.Field.div_mul_cancel_of_ne (1 : Rational) (enteringRatio side time) positive.ne',
    Point.Vector.scale_one] at actual
  exact congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) actual.symm

end Jacobian.Boundary

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
