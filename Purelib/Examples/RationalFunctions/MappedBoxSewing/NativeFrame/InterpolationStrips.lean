module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Perimeter
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Interpolation

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.BoundaryWord
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersCore
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersSeams

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.NativeFrame
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Endpoints
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Crossings

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Tangent
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Corner
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans

import Purelib.Data.Int.Arithmetic
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
public import Purelib.Geometry.Rational.Polygon.Turning.Realization
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reparameterization
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Polynomial.Multivariate.Rational.Dense
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Algebra.Quadratic.Pair.L1
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.List.Minimum
import Purelib.Polynomial.Bounds.Horner
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Polynomial.Multivariate.Rational.Bounds
import Purelib.Topology.Surface.Triangulation.Edge
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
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
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Interpolation.Strips

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.List
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_pos_direct)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Plane (Point)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- Read the same retained source-observation count of the original forward Arc segment spine. -/
public abbrev count : Nat := BoundaryWord.forwardOriginal.count.val

/-- Adopt a bounded cached position in that same actual original angular entry list. -/
@[expose]
public def entry (index : Fin count) : Fin (BoundaryWord.arcs.forward.get BoundaryWord.seamCell).entries.length :=
  Fin.cast BoundaryWord.forwardOriginal.count.property index

/-- Cache only the ordered view of the same original Arc edge payloads. -/
@[expose] public def phaseEdges : VectorData PolynomialEdge count :=
  vectorOfFn fun index => BoundaryWord.forward.edge (entry index)

/-- Every phase-edge view retains the same original independently compared coefficient owner. -/
public theorem phase_edge_original (index : Fin count) :
    phaseEdges.get index = BoundaryWord.forward.edge (entry index) := vectorOfFn_apply _ index

/-- Retain a typed view of each same original comparison without rerunning its independent scanner. -/
@[expose] public def phaseComparisons : DependentVector fun index : Fin count => Comparison (phaseEdges.get index) 1 :=
  .ofFn fun index => (BoundaryWord.forward.comparison (entry index)).cast (phase_edge_original index).symm

/-- Both true source endpoints come from the same original realized segment's opaque readback. -/
public theorem phase_parameters (index : Fin count) :
    (phaseEdges.get index).start = 0 ∧ (phaseEdges.get index).stop = 1 := by
  rewrite [phase_edge_original]
  exact BoundaryWord.forward.edge_parameters (entry index)

/-- Read each same retained comparison's true whole unit interval from its original edge parameters. -/
private theorem phase_interval (index : Fin count) :
    (phaseComparisons.get index).interval.lower = 0 ∧ (phaseComparisons.get index).interval.upper = 1 :=
  ⟨(phaseComparisons.get index).start_eq.trans (phase_parameters index).1,
   (phaseComparisons.get index).stop_eq.trans (phase_parameters index).2⟩

/-- Read the original strict leaf floors once for each saved phase comparison, outside both strip callbacks. -/
private def phaseFloors : VectorData (List Rational) count :=
  vectorOfFn fun index => (phaseComparisons.get index).traversal.cover.leaves.map
    (fun leaf => leaf.2.pivotCertificate.squaredFloor)

/-- Every cached floor list belongs to that same supplied comparison and its original retained cover. -/
private theorem phase_floors_original (index : Fin count) : phaseFloors.get index =
    (phaseComparisons.get index).traversal.cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor) :=
  vectorOfFn_apply _ index

/-- Materialize each genuinely missing strict phase-floor minimum once for both connector-strip families. -/
private def phasePayments : VectorData Rational count :=
  vectorOfFn fun index => Minimum.positiveMinimum (phaseFloors.get index)

/-- Each same saved whole Arc cover proves its retained floor minimum strictly positive. -/
private theorem phase_payment_positive (index : Fin count) : 0 < phasePayments.get index := by
  rewrite [phasePayments, vectorOfFn_apply]
  exact (phaseComparisons.get index).traversal.cover.leaves_floor_positive
    (phaseFloors.get index) (phase_floors_original index)

/-- Convert only the missing two-variable views of the same retained phase-edge coefficient tables once. -/
private def phaseCoordinates : VectorData (VectorData (Sparse Rational 2) 2) count :=
  vectorOfFn fun index =>
    let edge := phaseEdges.get index
    .cons (Sparse.ofDense 1 edge.realPart) (.cons (Sparse.ofDense 1 edge.imagPart) .nil)

/-- The actual converted phase coefficients retain their supplied original dense table at every parameter. -/
private theorem phase_value (index : Fin count) (parameters : Canonical) :
    let image := Grid.image (phaseCoordinates.get index 0) (phaseCoordinates.get index 1) parameters
    (⟨image.x, image.y⟩ : Pair Rational 1) = Path.value (phaseEdges.get index) 1 parameters.im := by
  dsimp only [phaseCoordinates]
  rewrite [vectorOfFn_apply]
  apply Pair.ext
  all_goals dsimp only [Grid.image, VectorData.get, Path.value]
  all_goals rewrite [Sparse.ofDense_eval]
  all_goals rfl

/-- The same original Arc cover pays the converted phase-coordinate image over the entire unit box. -/
private theorem phase_image_floor (index : Fin count) : Grid.ImageFloor
    (phaseCoordinates.get index 0) (phaseCoordinates.get index 1) Box.unit (phasePayments.get index) := by
  intro parameters inside
  have contained : (phaseComparisons.get index).interval.Contains parameters.im := by
    change (phaseComparisons.get index).interval.lower ≤ parameters.im ∧
      parameters.im ≤ (phaseComparisons.get index).interval.upper
    rewrite [(phase_interval index).1, (phase_interval index).2]
    exact ⟨inside.2.2.1, inside.2.2.2⟩
  have paid := (phaseComparisons.get index).traversal.cover.norm_one_lower
    (phaseFloors.get index) (phase_floors_original index) contained
  have original := congrArg (fun value : Pair Rational 1 => value.norm) (phase_value index parameters)
  rewrite [← vectorOfFn_apply (fun index => Minimum.positiveMinimum (phaseFloors.get index)) index] at paid
  change phasePayments.get index ≤ _ at paid
  exact paid.trans_eq (original.symm.trans (by
    change _ * _ + 1 * _ * _ = _ ^ 2 + _ ^ 2
    ring1))

/-- The two true phase jumps retain their actual next physical-side indices. -/
private def connectorSides : VectorData (Fin 4) 2 := .cons 2 (.cons 0 .nil)

/-- Adopt only the two existing complete physical lower-connector coefficient tables. -/
private def connectorEdges : VectorData PolynomialEdge 2 :=
  vectorOfFn fun jump => (sideWhole.get (connectorSides.get jump)).edges 0

/-- Each supplied connector coefficient owner is the same retained original whole-grid edge. -/
private theorem connector_edge_original (jump : Fin 2) : connectorEdges.get jump =
    (sideWhole.get (connectorSides.get jump)).edges 0 := vectorOfFn_apply _ jump

/-- Build the missing first-parameter polynomial views once, sharing them across every retained Arc entry. -/
private def connectorCoordinates : VectorData (VectorData (Sparse Rational 2) 2) 2 :=
  vectorOfFn fun jump =>
    let edge := connectorEdges.get jump
    .cons (Sparse.ofDense 0 edge.realPart) (.cons (Sparse.ofDense 0 edge.imagPart) .nil)

/-- Both converted connector coordinates read their same complete original physical lower edge. -/
private theorem connector_value (jump : Fin 2) (parameters : Canonical) :
    let image := Grid.image (connectorCoordinates.get jump 0) (connectorCoordinates.get jump 1) parameters
    (⟨image.x, image.y⟩ : Pair Rational 1) =
      let original := Grid.image (sideCoordinates (connectorSides.get jump) 0)
        (sideCoordinates (connectorSides.get jump) 1) (⟨parameters.re, 0⟩ : Canonical)
      (⟨original.x, original.y⟩ : Pair Rational 1) := by
  have original := (sideWhole.get (connectorSides.get jump)).value 0 parameters.re
  have fixed := Grid.WholeSides.unit_parameters
  rewrite [fixed.1, fixed.2.1, Cycle.bottom_parameter] at original
  have converted :
      (let image := Grid.image (connectorCoordinates.get jump 0) (connectorCoordinates.get jump 1) parameters
       (⟨image.x, image.y⟩ : Pair Rational 1)) = Path.value (connectorEdges.get jump) 1 parameters.re := by
    dsimp only [connectorCoordinates]
    rewrite [vectorOfFn_apply]
    apply Pair.ext
    all_goals dsimp only [Grid.image, VectorData.get, Path.value]
    all_goals rewrite [Sparse.ofDense_eval]
    all_goals rfl
  exact converted.trans ((congrArg (fun edge : PolynomialEdge => Path.value edge 1 parameters.re)
    (connector_edge_original jump)).trans original)

/-- The same original physical whole-grid floor pays the actual converted lower-connector image. -/
private theorem connector_image_floor (jump : Fin 2) : Grid.ImageFloor
    (connectorCoordinates.get jump 0) (connectorCoordinates.get jump 1) Box.unit Jacobian.floor := by
  intro parameters inside
  have parameter : Box.unit.Contains (⟨parameters.re, 0⟩ : Canonical) :=
    ⟨inside.1, inside.2.1, (by change (0 : Rational) ≤ 0; decide),
      (by change (0 : Rational) ≤ 1; decide)⟩
  have paid := side_image_floor (connectorSides.get jump) (⟨parameters.re, 0⟩ : Canonical) parameter
  have value := congrArg (fun point : Pair Rational 1 => point.re ^ 2 + point.im ^ 2)
    (connector_value jump parameters)
  exact paid.trans_eq value.symm

/-- Materialize precisely the genuine two-parameter phase/physical products from both retained coefficient banks. -/
public def coordinates : VectorData (VectorData (VectorData (Sparse Rational 2) 2) count) 2 :=
  vectorOfFn fun jump => vectorOfFn fun index =>
    Grid.product (phaseCoordinates.get index) (connectorCoordinates.get jump)

/-- Every stored strip retains the exact original pair-product constructor and both supplied parents. -/
private theorem coordinates_original (jump : Fin 2) (index : Fin count) :
    (coordinates.get jump).get index =
      Grid.product (phaseCoordinates.get index) (connectorCoordinates.get jump) := by
  dsimp only [coordinates]
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- The product of the genuine Arc and physical connector payments is strictly positive. -/
private theorem floor_positive (index : Fin count) : 0 < phasePayments.get index * Jacobian.floor :=
  mul_pos_direct (phase_payment_positive index) Jacobian.floor_positive

/-- Both same original coefficient owners and their genuine whole-image payments certify each actual strip. -/
private theorem image_floor (jump : Fin 2) (index : Fin count) : Grid.ImageFloor
    ((coordinates.get jump).get index 0) ((coordinates.get jump).get index 1) Box.unit
      (phasePayments.get index * Jacobian.floor) := by
  rewrite [coordinates_original]
  exact Grid.product_floor (phaseCoordinates.get index) (connectorCoordinates.get jump) Box.unit
    (phasePayments.get index) Jacobian.floor (phase_payment_positive index).le
    (phase_image_floor index) (connector_image_floor jump)

/-- Every actual strip reads the same retained Arc segment on its full physical connector, at both parameters.

The coefficients are the supplied original dense edge tables converted
by their exact sparse readbacks. This is a full point relation retaining
the original phase path and moving connector; it supplies no winding,
source balance or phase-jump count.
-/
private theorem value (jump : Fin 2) (index : Fin count) (parameters : Canonical) :
    (let image := Grid.image ((coordinates.get jump).get index 0)
       ((coordinates.get jump).get index 1) parameters
     (⟨image.x, image.y⟩ : Pair Rational 1)) =
      Path.value (phaseEdges.get index) 1 parameters.im *
        physicalPoint false (connectorSides.get jump) (⟨parameters.re, 0⟩ : Canonical) := by
  rewrite [coordinates_original]
  have product := congrArg (fun image : Point Rational => (⟨image.x, image.y⟩ : Pair Rational 1))
    (Grid.product_value (phaseCoordinates.get index) (connectorCoordinates.get jump) parameters)
  have scalar (a b : Point Rational) : (⟨a.x * b.x - a.y * b.y, a.y * b.x + a.x * b.y⟩ : Pair Rational 1) =
      (⟨a.x, a.y⟩ : Pair Rational 1) * ⟨b.x, b.y⟩ := by
    apply Pair.ext
    all_goals dsimp only [Pair.mul_re, Pair.mul_im]
    all_goals ring1
  exact product.trans ((scalar _ _).trans
    (congrArg₂ (fun first last : Pair Rational 1 => first * last)
      (phase_value index parameters) (connector_value jump parameters)))

open Purelib.Polynomial.Bounds (Horner)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Data.List
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Traces.Sources.Chords

/-- Read both same retained strip coordinate polynomials at their actual occurrence. -/
public abbrev coordinate (jump : Fin 2) (index : Fin count) := (coordinates.get jump).get index

/-- Retain the shared unit-box coefficient radius once before any strip coefficient supplier. -/
private def radius : Rational := Box.unit.normSqBound

/-- Build precisely the missing strip Horner pairs from their retained coefficient tables once. -/
private def bounds : VectorData (VectorData (Horner × Horner) count) 2 :=
  vectorOfFn fun jump => vectorOfFn fun index =>
    let actual := coordinate jump index
    (Sparse.Bounds.bounds (actual 0) radius, Sparse.Bounds.bounds (actual 1) radius)

/-- Every saved bound pair retains its same original strip coordinates and box radius. -/
private theorem bounds_original (jump : Fin 2) (index : Fin count) :
    (bounds.get jump).get index =
      (Sparse.Bounds.bounds (coordinate jump index 0) Box.unit.normSqBound,
       Sparse.Bounds.bounds (coordinate jump index 1) Box.unit.normSqBound) := by
  dsimp only [bounds]
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- Cache each actual product payment once before either strip preparation callback. -/
public def payments : VectorData Rational count := vectorOfFn fun index => phasePayments.get index * Jacobian.floor

/-- The same Arc and physical connector floors make every cached payment strictly positive. -/
public theorem payment_positive (index : Fin count) : 0 < payments.get index := by
  dsimp only [payments]
  rewrite [vectorOfFn_apply]
  exact floor_positive index

/-- Each cached payment belongs to the same full retained product-coordinate image. -/
public theorem paid_image (jump : Fin 2) (index : Fin count) :
    Grid.ImageFloor (coordinate jump index 0) (coordinate jump index 1) Box.unit (payments.get index) := by
  dsimp only [payments]
  rewrite [vectorOfFn_apply]
  exact image_floor jump index

/-- The exact prepared-grid family retains both original coefficient indices and the shared true payment. -/
private abbrev Prepared (jump : Fin 2) (index : Fin count) :=
  {actual : Grid.Prepared Box.unit (coordinate jump index 0) (coordinate jump index 1)
    ((bounds.get jump).get index).1 ((bounds.get jump).get index).2 (payments.get index) //
      Grid.CanonicalVertices actual}

/-- Build only the missing original strip leaf-bank from its same retained coefficient and floor caches. -/
private def prepareAt (jump : Fin 2) (index : Fin count) : Prepared jump index :=
  let horizontal := congrArg Prod.fst (bounds_original jump index)
  let vertical := congrArg Prod.snd (bounds_original jump index)
  let actual := Grid.ofBounds Box.unit (coordinate jump index 0) (coordinate jump index 1)
    ((bounds.get jump).get index).1 ((bounds.get jump).get index).2 horizontal vertical
    (payments.get index) (payment_positive index) (paid_image jump index)
  ⟨actual, Grid.ofBounds_vertices Box.unit (coordinate jump index 0) (coordinate jump index 1)
    ((bounds.get jump).get index).1 ((bounds.get jump).get index).2 horizontal vertical
    (payments.get index) (payment_positive index) (paid_image jump index)⟩

/-- Materialize each genuinely missing actual strip preparation once outside all boundary and query readers. -/
private def preparations : DependentVector fun jump : Fin 2 => DependentVector (Prepared jump) :=
  .ofFn fun jump => .ofFn fun index => prepareAt jump index

/-- The original strip-grid view retains its same complete preparation parent. -/
private abbrev grid (jump : Fin 2) (index : Fin count) := ((preparations.get jump).get index).val

/-- Fill the actual retained strip grids once, adopting their original independently scanned leaf payloads. -/
private def fillings : DependentVector fun jump : Fin 2 =>
    DependentVector (fun index : Fin count => Grid.Filled (grid jump index)) :=
  .ofFn fun jump => .ofFn fun index => Grid.fill (grid jump index) Cycle.proper

/-- Materialize each original boundary-side decomposition once at the same retained strip depth. -/
private def decompositions : DependentVector fun jump : Fin 2 =>
    DependentVector (fun index : Fin count => PreparedBoxPartitions.SideDecomposition (grid jump index).1) :=
  .ofFn fun jump => .ofFn fun index => PreparedBoxPartitions.decomposeSides (grid jump index).1

/-- Every saved strip decomposition retains its exact original depth constructor. -/
private theorem decomposition_original (jump : Fin 2) (index : Fin count) :
    (decompositions.get jump).get index = PreparedBoxPartitions.decomposeSides (grid jump index).1 := by
  dsimp only [decompositions]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- Retain the genuinely missing ordered strip boundary code words once at their exact leaf-list bounds. -/
private def codes : DependentVector fun jump : Fin 2 => DependentVector fun index : Fin count =>
    VectorData (List (Fin (grid jump index).leaves.length)) 4 :=
  .ofFn fun jump => .ofFn fun index => Grid.sideIndices (grid jump index) ((decompositions.get jump).get index)

/-- Every actual strip code bank adopts its same saved depth decomposition. -/
private theorem codes_original (jump : Fin 2) (index : Fin count) :
    (codes.get jump).get index = Grid.sideIndices (grid jump index) ((decompositions.get jump).get index) := by
  dsimp only [codes]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- The supplied strip code word is the original boundary occurrence list of its same retained grid. -/
private theorem code_boundary (jump : Fin 2) (index : Fin count) (side : Fin 4) :
    (codes.get jump).get index side = Grid.boundaryIndices (grid jump index) side :=
  (congrArg (fun row : VectorData (List (Fin (grid jump index).leaves.length)) 4 => row side)
    (codes_original jump index)).trans
      (Grid.sideIndices_original (grid jump index) ((decompositions.get jump).get index)
        (decomposition_original jump index) side)

/-- The original slot bank keeps the actual retained filling mesh as its index owner. -/
private abbrev Slots (jump : Fin 2) (index : Fin count) :=
  VectorData (List (Fin ((fillings.get jump).get index).realization.mesh.triangulation.boundary.length)) 4

/-- Exact strip selection relates the same bounded code and filling-slot occurrences. -/
private def Selection (jump : Fin 2) (index : Fin count) (side : Fin 4) (slots : Slots jump index) : Prop :=
  List.Forall₂ (fun code slot =>
    ((fillings.get jump).get index).realization.incidence.slot
      (Grid.boundaryCorner (grid jump index) ((fillings.get jump).get index).realization.mesh code side) =
        .boundary slot)
    ((codes.get jump).get index side) (slots side)

/-- Construct only the missing checked boundary slots of each same actual strip filling. -/
private def slotsAt (jump : Fin 2) (index : Fin count) : Slots jump index :=
  Grid.boundarySlots (grid jump index) ((fillings.get jump).get index).realization.mesh
    ((fillings.get jump).get index).realization.incidence Cycle.proper
    ((preparations.get jump).get index).property ((codes.get jump).get index) (code_boundary jump index)

/-- Retain all complete strip slot words once outside the boundary comparison callbacks. -/
private def slots : DependentVector fun jump : Fin 2 => DependentVector (Slots jump) :=
  .ofFn fun jump => .ofFn fun index => slotsAt jump index

/-- The saved strip slot bank retains the original checked selector output. -/
private theorem slots_original (jump : Fin 2) (index : Fin count) :
    (slots.get jump).get index = slotsAt jump index := by
  dsimp only [slots]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- Actual original filling incidence proves every same retained strip code/slot pairing. -/
private theorem selected (jump : Fin 2) (index : Fin count) (side : Fin 4) :
    Selection jump index side ((slots.get jump).get index) :=
  Eq.mpr (congrArg (Selection jump index side) (slots_original jump index))
    (Grid.boundarySlots_retained (grid jump index) ((fillings.get jump).get index).realization.mesh
      ((fillings.get jump).get index).realization.incidence Cycle.proper
      ((preparations.get jump).get index).property ((codes.get jump).get index) (code_boundary jump index) side)

/-- Independently scan the four genuinely new whole strip edges and retain their same original raw reversal once. -/
@[expose] public def whole : DependentVector fun jump : Fin 2 => DependentVector fun index : Fin count =>
    Grid.WholeSides (coordinate jump index 0) (coordinate jump index 1) Box.unit :=
  .ofFn fun jump => .ofFn fun index => Grid.WholeSides.prepare
    (coordinate jump index 0) (coordinate jump index 1) Box.unit
    (payments.get index) (payment_positive index) (paid_image jump index)

/-- The supplied strip edge values read the same original filled box-side interpolation. -/
private theorem side_value (jump : Fin 2) (index : Fin count) (side : Fin 4)
    (direct : side = 0 ∨ side = 1 ∨ side = 2) (time : Rational) :
    Path.value (((whole.get jump).get index).edges side) (1 : Rational) time =
      let parameters := Affine.line (Box.Gaussian.Corners.sideStart Box.unit side)
        (Box.Gaussian.Corners.sideFinish Box.unit side - Box.Gaussian.Corners.sideStart Box.unit side) time
      let image := Grid.image (coordinate jump index 0) (coordinate jump index 1) parameters
      (⟨image.x, image.y⟩ : Pair Rational 1) := by
  have actual := ((whole.get jump).get index).value side time
  rcases direct with rfl | rfl | rfl
  all_goals exact actual

/-- The same saved raw reversal keeps the true descending left side at its reverse source parameter. -/
private theorem left_value (jump : Fin 2) (index : Fin count) (time : Rational) :
    Path.value (((whole.get jump).get index).edges 3).reverse (1 : Rational) time =
      let parameters := Affine.line (Box.Gaussian.Corners.sideStart Box.unit 3)
        (Box.Gaussian.Corners.sideFinish Box.unit 3 - Box.Gaussian.Corners.sideStart Box.unit 3) (1 - time)
      let image := Grid.image (coordinate jump index 0) (coordinate jump index 1) parameters
      (⟨image.x, image.y⟩ : Pair Rational 1) := by
  change Path.value (((whole.get jump).get index).edges 3) (1 : Rational) time = _
  have actual := ((whole.get jump).get index).value 3 time
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2] at actual
  exact actual.trans (congrArg (fun parameters : Canonical =>
    let image := Grid.image (coordinate jump index 0) (coordinate jump index 1) parameters
    (⟨image.x, image.y⟩ : Pair Rational 1))
    (Affine.line_reverse (⟨0, 1⟩ : Canonical) ⟨0, 0⟩ time))

/-- Genuine strip filling determines the complete oriented connector correction of its same independent whole scans.

The leaf geometry, checked code/slot incidence and original raw reversal
derive this relation. Every scan and full lifted turn remains its actual
owner; no proposed winding, phase-jump count or source equality is given.
-/
private theorem connector_turn (jump : Fin 2) (index : Fin count) :
    Lifted.compose (((whole.get jump).get index).comparisons.get 0).traversal.turn
      (Lifted.compose (((whole.get jump).get index).comparisons.get 1).traversal.turn
        (((whole.get jump).get index).comparisons.get 2).traversal.turn) =
      (((whole.get jump).get index).comparisons.get 3).traversal.turn :=
  Grid.Filled.connector_turn ((fillings.get jump).get index) Cycle.proper
    ((preparations.get jump).get index).property ((decompositions.get jump).get index)
    (decomposition_original jump index) ((codes.get jump).get index) (codes_original jump index)
    ((slots.get jump).get index) (selected jump index)
    (((whole.get jump).get index).comparisons.get 0) (((whole.get jump).get index).comparisons.get 1)
    (((whole.get jump).get index).comparisons.get 2) (((whole.get jump).get index).comparisons.get 3)
    ((whole.get jump).get index).backward (((whole.get jump).get index).unit 0)
    (((whole.get jump).get index).unit 1) (((whole.get jump).get index).unit 2)
    (((whole.get jump).get index).unit 3)
    (side_value jump index 0 (.inl rfl)) (side_value jump index 1 (.inr (.inl rfl)))
    (side_value jump index 2 (.inr (.inr rfl))) (left_value jump index)
    ((whole.get jump).get index).backward_original

/-- Retain the same two genuine positive clearing payments of the eastern connector endpoints once. -/
private def eastFactors : Rational × Rational := (baseSquare 0 0, sideSquare 0 0)

/-- Both cached endpoint payments are strictly positive by the original denominator bounds. -/
private theorem east_positive : 0 < eastFactors.1 ∧ 0 < eastFactors.2 :=
  ⟨base_square_positive 0 0, side_square_positive 0 0⟩

/-- The same eastern base connector ends on the actual positive base-Jacobian first axis. -/
private theorem east_base : physicalPoint false 0 (⟨0, 0⟩ : Canonical) =
    Pair.scale eastFactors.1 (⟨1, 0⟩ : Pair Rational 1) := by
  have original := (sideWhole.get 0).value 3 0
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2, Cycle.raw_parameter] at original
  have ray : referenceRays.get 0 = (⟨1, 0⟩ : Canonical) := by
    rewrite [reference_ray, base_matrix_value]
    decide
  have actual := base_side_value 0 0
  rewrite [ray] at actual
  exact original.symm.trans actual

/-- The same eastern terminal connector ends on its retained physical source tangent with its own clearing payment. -/
private theorem east_terminal : physicalPoint false 0 (⟨1, 0⟩ : Canonical) =
    Pair.scale eastFactors.2 (⟨1, 0⟩ : Pair Rational 1) := by
  have actual := side_terminal 0 0
  rewrite [Endpoints.point_value] at actual
  exact actual

/-- Right multiplication by the positively scaled included axis preserves the full pair vector. -/
private theorem multiply_axis (point : Pair Rational 1) (factor : Rational) :
    point * Pair.scale factor (⟨1, 0⟩ : Pair Rational 1) = Pair.scale factor point := by
  apply Pair.ext
  · change point.re * (factor * 1) - 1 * point.im * (factor * 0) = factor * point.re
    ring1
  · change point.re * (factor * 0) + point.im * (factor * 1) = factor * point.im
    ring1

/-- Both actual east-strip restrictions retain the original phase edge and their own positive endpoint scale. -/
private theorem east_vertical (index : Fin count) (side : Fin 4) (selected : side = 1 ∨ side = 3)
    (time : Rational) :
    Path.value (((whole.get 1).get index).edges side) (1 : Rational) time =
      Pair.scale (if side.val = 1 then eastFactors.2 else eastFactors.1)
        (Path.value (phaseEdges.get index) 1 time) := by
  have actual := ((whole.get 1).get index).value side time
  have parameters := Grid.WholeSides.unit_parameters
  rcases selected with rfl | rfl
  · rewrite [parameters.2.2.1, parameters.2.2.2.1, right_parameter] at actual
    apply actual.trans
    have product := value 1 index (⟨1, time⟩ : Canonical)
    change _ = Path.value (phaseEdges.get index) 1 time * physicalPoint false 0 (⟨1, 0⟩ : Canonical) at product
    rewrite [east_terminal] at product
    exact product.trans (multiply_axis _ _)
  · rewrite [parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2, Cycle.raw_parameter] at actual
    apply actual.trans
    have product := value 1 index (⟨0, time⟩ : Canonical)
    change _ = Path.value (phaseEdges.get index) 1 time * physicalPoint false 0 (⟨0, 0⟩ : Canonical) at product
    rewrite [east_base] at product
    exact product.trans (multiply_axis _ _)

/-- Read the same newly retained eastern strip boundary comparison without reconstructing its scan. -/
public abbrev eastScan (index : Fin count) (side : Fin 4) :=
  ((whole.get 1).get index).comparisons.get side

/-- Both original independent scans retain the same true unit source interval. -/
private theorem east_interval (index : Fin count) (side : Fin 4) :
    (phaseComparisons.get index).interval = (eastScan index side).interval :=
  (Traces.Sources.interval_original _ (phase_interval index).1 (phase_interval index).2).trans
    (Traces.Sources.interval_original _
      ((eastScan index side).start_eq.trans (((whole.get 1).get index).unit side).1)
      ((eastScan index side).stop_eq.trans (((whole.get 1).get index).unit side).2)).symm

/-- Actual whole-curve scaling preserves the full independent east boundary readings, including both cut endpoints. -/
public theorem east_readings (index : Fin count) (side : Fin 4) (selected : side = 1 ∨ side = 3) :
    (eastScan index side).traversal.crossings = (phaseComparisons.get index).traversal.crossings ∧
    (eastScan index side).traversal.turn = (phaseComparisons.get index).traversal.turn ∧
    (((whole.get 1).get index).edges side).doubledWinding = (phaseEdges.get index).doubledWinding ∧
    (eastScan index side).traversal.initial.direction =
      (phaseComparisons.get index).traversal.initial.direction ∧
    (eastScan index side).traversal.terminal.direction =
      (phaseComparisons.get index).traversal.terminal.direction ∧
    Path.Winding.quarterPhase (((whole.get 1).get index).edges side)
      (((whole.get 1).get index).edges side).start =
        Path.Winding.quarterPhase (phaseEdges.get index) (phaseEdges.get index).start ∧
    Path.Winding.quarterPhase (((whole.get 1).get index).edges side)
      (((whole.get 1).get index).edges side).stop =
        Path.Winding.quarterPhase (phaseEdges.get index) (phaseEdges.get index).stop := by
  let factor : Rational → Rational := fun _ => if side.val = 1 then eastFactors.2 else eastFactors.1
  have positive : ∀ time, (phaseComparisons.get index).interval.Contains time → 0 < factor time := by
    intro time _
    rcases selected with rfl | rfl
    · exact east_positive.2
    · exact east_positive.1
  have scaled : ∀ time, (phaseComparisons.get index).interval.Contains time →
      Path.value (((whole.get 1).get index).edges side) (1 : Rational) time =
        Pair.scale (factor time) (Path.value (phaseEdges.get index) 1 time) :=
    fun time _ => east_vertical index side selected time
  have directions := (phaseComparisons.get index).directions_eq_of_positive_scale
    (eastScan index side) (east_interval index side) factor positive scaled
  have phases := (phaseComparisons.get index).quarterPhases_eq_of_positive_scale
    (eastScan index side) (east_interval index side) factor positive scaled
  exact ⟨(phaseComparisons.get index).crossings_eq_of_positive_scale
      (eastScan index side) (east_interval index side) factor positive scaled,
    (phaseComparisons.get index).turn_eq_of_positive_scale
      (eastScan index side) (east_interval index side) factor positive scaled,
    (phaseComparisons.get index).raw_eq_of_positive_scale
      (eastScan index side) (east_interval index side) factor positive scaled,
    directions.1, directions.2, phases.1, phases.2⟩

/-- The same typed phase comparison adopts only its original Arc edge index, preserving the complete original count. -/
private theorem phase_count (index : Fin count) :
    (phaseComparisons.get index).traversal.crossings =
      (BoundaryWord.forward.comparison (entry index)).traversal.crossings := by
  dsimp only [phaseComparisons]
  rewrite [DependentVector.ofFn_get, Path.Winding.Comparison.cast_crossings]
  rfl

/-- Retain the signed sum computed from the same independent east strip right-boundary scans once. -/
@[expose] public def eastCount : Int :=
  (List.ofFn fun index : Fin count => (eastScan index 1).traversal.crossings).foldr Int.add 0

/-- The actual strip scans derive the same ordered count as their original retained eastern Arc coordinate chain. -/
public theorem east_count : eastCount = BoundaryWord.forward.chain.crossings := by
  have rows := OfFn.Basic.ofFn_congr (fun index : Fin count =>
    (east_readings index 1 (.inl rfl)).1.trans (phase_count index))
  have reindexed := OfFn.Basic.ofFn_cast BoundaryWord.forwardOriginal.count.property
    (fun index => (BoundaryWord.forward.comparison index).traversal.crossings)
  change (List.ofFn fun index : Fin count =>
      (BoundaryWord.forward.comparison (entry index)).traversal.crossings) = _ at reindexed
  exact ((congrArg (fun entries : List Int => entries.foldr Int.add 0) rows).trans
    (congrArg (fun entries : List Int => entries.foldr Int.add 0) reindexed)).trans
      BoundaryWord.forward.comparison_crossings

/-- The eastern strip source reading retains the same complete original output, two anchors and shared period. -/
private def EastReading :=
  Endpoint.Reading
    BoundaryWord.forwardOriginal.folds.1 BoundaryWord.middleAnchor.fold.1 BoundaryWord.loopAnchor.fold.1
      Anchors.canonicalFolds.1 eastCount

/-- The retained eastern source controller reads the independently derived strip count at both same complete anchors.

Only the proven integer equality transports the original completed reader.
Its actual programme, whole output, canonical period, endpoint observations
and comparison controller remain the same saved original payloads.
-/
private def east_source : EastReading :=
  Eq.mpr (congrArg (fun count : Int =>
    Endpoint.Reading
      BoundaryWord.forwardOriginal.folds.1 BoundaryWord.middleAnchor.fold.1 BoundaryWord.loopAnchor.fold.1
        Anchors.canonicalFolds.1 count) east_count) Perimeter.eastInput.2.2

open Jacobian.Boundary.PhysicalSources
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization
open Purelib.Data.Rat

/-- Retain the same actual independently normalized south endpoint as the west phase action. -/
private def south : Direction (1 : Rational) := (Relative.Scans.lineScans.get 3).traversal.terminal.direction

/-- The saved terminal sample reads its true south coordinate, with no new direction or anchor construction. -/
private theorem south_value : south.value = (⟨0, -1⟩ : Pair Rational 1) := by
  have actual := Corners.Seams.relative_terminal_value 3
  change south.value = Direction.normalizedPair (⟨0, -1⟩ : Pair Rational 1) at actual
  exact actual.trans (by decide)

/-- Multiplication by this actual south direction preserves every L1 unit normalization. -/
private theorem south_normalized (direction : Direction (1 : Rational)) :
    (south.value * direction.value).l1Norm = 1 := by
  have product : south.value * direction.value =
      (⟨direction.value.im, direction.value.re⟩ : Pair Rational 1).conjugate := by
    rewrite [south_value]
    apply Pair.ext
    all_goals dsimp only [Pair.mul_re, Pair.mul_im, Pair.conjugate]
    all_goals ring1
  have swapped : (⟨direction.value.im, direction.value.re⟩ : Pair Rational 1).l1Norm =
      direction.value.l1Norm := by
    change Fraction.abs direction.value.im + Fraction.abs direction.value.re =
      Fraction.abs direction.value.re + Fraction.abs direction.value.im
    ring1
  exact (congrArg Pair.l1Norm product).trans ((Pair.l1Norm_conjugate _).trans
    (swapped.trans direction.normalized))

/-- The saved east source begins at its actual normalized nontrivial face-reference phase. -/
private theorem east_phase : BoundaryWord.middle.value = Direction.normalizedPair (⟨1, -2⟩ : Pair Rational 1) := by
  have actual := Corners.Seams.east_corner_endpoint
  rewrite [Corners.point_value] at actual
  exact actual.symm

/-- The saved west source begins at the same actual normalized moving native endpoint. -/
private theorem west_phase : Corners.Seams.start.value =
    Direction.normalizedPair (⟨-4, -2⟩ : Pair Rational 1) := by
  have actual := (congrArg Direction.value Corners.Seams.native_phase).trans (Endpoints.initial_value 2)
  rewrite [Endpoints.point_value] at actual
  exact actual

/-- True original sample coordinates derive the south action on the two complete retained initial rays. -/
private theorem west_base : Corners.Seams.start = Direction.multiply common.positive south BoundaryWord.middle := by
  apply Direction.ext
  change Corners.Seams.start.value = Direction.normalizedPair (south.value * BoundaryWord.middle.value)
  rewrite [south_value, east_phase, west_phase]
  decide

/-- The same ordered Arc steps derive the full west/east affine curve map at every retained occurrence and parameter. -/
private theorem west_value (index : Fin count) (time : Rational) :
    Path.value (Corners.Seams.forward.edge (entry index)) (1 : Rational) time =
      south.value * Path.value (phaseEdges.get index) 1 time := by
  rewrite [phase_edge_original]
  exact CoordinateRealization.edge_value_of_multiply south south_normalized BoundaryWord.forward Corners.Seams.forward
    west_base (entry index) time

/-- Retain the two original positive clearing squares at the actual western connector endpoints once. -/
@[expose] public def westFactors : Rational × Rational := (baseSquare 2 0, sideSquare 2 0)

/-- The original same whole-domain denominator bounds pay both saved west endpoint factors. -/
public theorem west_positive : 0 < westFactors.1 ∧ 0 < 2 * westFactors.2 :=
  ⟨base_square_positive 2 0,
    Fraction.Order.Arithmetic.mul_pos_direct (by decide) (side_square_positive 2 0)⟩

/-- The full terminal western connector retains its actual moving physical south vector and clearing square. -/
private theorem west_terminal : physicalPoint false 2 (⟨1, 0⟩ : Canonical) =
    Pair.scale westFactors.2 (⟨0, -2⟩ : Pair Rational 1) := by
  have actual := (PhysicalSources.image false 2 0).symm.trans (PhysicalSources.tangent_value 2 0)
  rewrite [Jacobian.jacobian_value, source_point, source_tangent] at actual
  exact actual

/-- The same western base connector retains its original negative first axis under the nonidentity base Jacobian. -/
private theorem west_base_point : physicalPoint false 2 (⟨0, 0⟩ : Canonical) =
    Pair.scale westFactors.1 (⟨-1, 0⟩ : Pair Rational 1) := by
  have original := (sideWhole.get 2).value 3 0
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2, Cycle.raw_parameter] at original
  have ray : referenceRays.get 2 = (⟨-1, 0⟩ : Canonical) := by
    rewrite [reference_ray, base_matrix_value]
    decide
  have actual := base_side_value 2 0
  rewrite [ray] at actual
  exact original.symm.trans actual

/-- The new strip right boundary is the genuine west-shifted Arc curve with its positive physical endpoint factor. -/
private theorem west_right (index : Fin count) (time : Rational) :
    Path.value (((whole.get 0).get index).edges 1) (1 : Rational) time =
      Pair.scale (2 * westFactors.2) (Path.value (Corners.Seams.forward.edge (entry index)) 1 time) := by
  have actual := ((whole.get 0).get index).value 1 time
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [parameters.2.2.1, parameters.2.2.2.1, right_parameter] at actual
  apply actual.trans
  have product := value 0 index (⟨1, time⟩ : Canonical)
  change _ = Path.value (phaseEdges.get index) 1 time * physicalPoint false 2 (⟨1, 0⟩ : Canonical) at product
  rewrite [west_terminal] at product
  apply product.trans
  rewrite [west_value, south_value]
  apply Pair.ext
  all_goals dsimp only [Pair.mul_re, Pair.mul_im, Pair.scale]
  all_goals ring1

/-- The raw left boundary has its own negative-axis phase action, distinct from the physical south action. -/
public theorem west_raw (index : Fin count) (time : Rational) :
    Path.value (((whole.get 0).get index).edges 3) (1 : Rational) time =
      Pair.scale westFactors.1 ((⟨-1, 0⟩ : Pair Rational 1) * Path.value (phaseEdges.get index) 1 time) := by
  have actual := ((whole.get 0).get index).value 3 time
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2, Cycle.raw_parameter] at actual
  apply actual.trans
  have product := value 0 index (⟨0, time⟩ : Canonical)
  change _ = Path.value (phaseEdges.get index) 1 time * physicalPoint false 2 (⟨0, 0⟩ : Canonical) at product
  rewrite [west_base_point] at product
  apply product.trans
  apply Pair.ext
  all_goals dsimp only [Pair.mul_re, Pair.mul_im, Pair.scale]
  all_goals ring1

/-- Read the same retained west-shifted original comparison at its exact ordered Arc entry. -/
public abbrev westComparison (index : Fin count) := Corners.Seams.forward.comparison (entry index)

/-- The same new western strip right boundary retains its independent original whole comparison. -/
public abbrev westScan (index : Fin count) := ((whole.get 0).get index).comparisons.get 1

/-- Both true independently retained source intervals are the original unit interval. -/
private theorem west_interval (index : Fin count) : (westComparison index).interval = (westScan index).interval :=
  (Traces.Sources.interval_original _
    ((westComparison index).start_eq.trans (Corners.Seams.forward.edge_parameters (entry index)).1)
    ((westComparison index).stop_eq.trans (Corners.Seams.forward.edge_parameters (entry index)).2)).trans
      (Traces.Sources.interval_original _
        ((westScan index).start_eq.trans (((whole.get 0).get index).unit 1).1)
        ((westScan index).stop_eq.trans (((whole.get 0).get index).unit 1).2)).symm

/-- Positive full-curve transport keeps both real west scans' complete counts, raw index, turns and endpoint cuts. -/
public theorem west_readings (index : Fin count) :
    (westScan index).traversal.crossings = (westComparison index).traversal.crossings ∧
    (westScan index).traversal.turn = (westComparison index).traversal.turn ∧
    (((whole.get 0).get index).edges 1).doubledWinding =
      (Corners.Seams.forward.edge (entry index)).doubledWinding ∧
    (westScan index).traversal.initial.direction = (westComparison index).traversal.initial.direction ∧
    (westScan index).traversal.terminal.direction = (westComparison index).traversal.terminal.direction ∧
    Path.Winding.quarterPhase (((whole.get 0).get index).edges 1)
      (((whole.get 0).get index).edges 1).start =
        Path.Winding.quarterPhase (Corners.Seams.forward.edge (entry index))
          (Corners.Seams.forward.edge (entry index)).start ∧
    Path.Winding.quarterPhase (((whole.get 0).get index).edges 1)
      (((whole.get 0).get index).edges 1).stop =
        Path.Winding.quarterPhase (Corners.Seams.forward.edge (entry index))
          (Corners.Seams.forward.edge (entry index)).stop := by
  let factor : Rational → Rational := fun _ => 2 * westFactors.2
  have positive : ∀ time, (westComparison index).interval.Contains time → 0 < factor time :=
    fun _ _ => west_positive.2
  have scaled : ∀ time, (westComparison index).interval.Contains time →
      Path.value (((whole.get 0).get index).edges 1) (1 : Rational) time =
        Pair.scale (factor time)
          (Path.value (Corners.Seams.forward.edge (entry index)) 1 time) := fun time _ => west_right index time
  have directions := (westComparison index).directions_eq_of_positive_scale
    (westScan index) (west_interval index) factor positive scaled
  have phases := (westComparison index).quarterPhases_eq_of_positive_scale
    (westScan index) (west_interval index) factor positive scaled
  exact ⟨(westComparison index).crossings_eq_of_positive_scale
      (westScan index) (west_interval index) factor positive scaled,
    (westComparison index).turn_eq_of_positive_scale
      (westScan index) (west_interval index) factor positive scaled,
    (westComparison index).raw_eq_of_positive_scale
      (westScan index) (west_interval index) factor positive scaled,
    directions.1, directions.2, phases.1, phases.2⟩

/-- Retain the actual signed whole right-boundary count of the same new western strip bank once. -/
@[expose] public def westCount : Int :=
  (List.ofFn fun index : Fin count => (westScan index).traversal.crossings).foldr Int.add 0

/-- Actual full-curve scan transport derives the original shifted Arc's entire ordered coordinate-chain count. -/
private theorem west_count : westCount = Corners.Seams.forward.chain.crossings := by
  have rows := OfFn.Basic.ofFn_congr (fun index : Fin count => (west_readings index).1)
  have reindexed := OfFn.Basic.ofFn_cast BoundaryWord.forwardOriginal.count.property
    (fun index => (Corners.Seams.forward.comparison index).traversal.crossings)
  change (List.ofFn fun index : Fin count =>
      (Corners.Seams.forward.comparison (entry index)).traversal.crossings) = _ at reindexed
  exact ((congrArg (fun entries : List Int => entries.foldr Int.add 0) rows).trans
    (congrArg (fun entries : List Int => entries.foldr Int.add 0) reindexed)).trans
      Corners.Seams.forward.comparison_crossings

/-- Project the same already retained full Arc displacement without rebuilding an original coordinate chain. -/
@[expose]
public def phaseTurn : Lifted (1 : Rational) := (BoundaryWord.arcs.forward.get BoundaryWord.seamCell).displacement

/-- Both full original shifted realizations retain the same complete Arc lift, with their own actual scanner bases. -/
public theorem phase_turns : BoundaryWord.forward.chain.turn = phaseTurn ∧
    Corners.Seams.forward.chain.turn = phaseTurn :=
  ⟨(BoundaryWord.arcs.forward.get BoundaryWord.seamCell).realize_turn BoundaryWord.middle,
    Corners.Seams.forward_turn⟩

/-- Cache both genuine included-cut carries of the two retained initial rays against the same original full lift. -/
@[expose] public def phaseCarries : Int × Int :=
  (Direction.carry common.positive BoundaryWord.middle phaseTurn.direction,
   Direction.carry common.positive Corners.Seams.start phaseTurn.direction)

/-- The two actual independent scan counts differ by their complete original positive-cut carry correction.

The fixed south action changes the initial branch. Both counts are derived
from their own retained scans and the same original complete Arc lift;
the two carries remain explicit and are not assumed equal or zero.
-/
public theorem west_carry : westCount = eastCount + phaseCarries.2 - phaseCarries.1 := by
  have first := BoundaryWord.forward.crossings_eq_carry
  have last := Corners.Seams.forward.crossings_eq_carry
  rewrite [phase_turns.1, ← east_count] at first
  rewrite [phase_turns.2, ← west_count] at last
  change eastCount = phaseTurn.winding + phaseCarries.1 at first
  change westCount = phaseTurn.winding + phaseCarries.2 at last
  omega0

/-- Genuine reversal retains the negative of that same independently derived full west count. -/
public theorem west_reverse_count : Corners.Seams.reversePath.crossings = -westCount := by
  have actual : Corners.Seams.backwards.crossings = -Corners.Seams.forward.chain.crossings :=
    Corners.Seams.backwards.crossings_eq
  change Corners.Seams.backwards.crossings = -westCount
  exact actual.trans (congrArg Int.neg west_count.symm)

/-- The actual western inverse source retains both complete old anchors, its original output and shared period. -/
private def WestReading (count : Int) := Endpoint.Reading Corners.Seams.observed.output
  Corners.Seams.firstAnchor.fold.1 Corners.Seams.middleAnchor.fold.1 Anchors.canonicalFolds.1 count

/-- Adopt the same completed reverse-source controller at its actual independently derived negative strip count. -/
private def west_source : WestReading (-westCount) :=
  Eq.mp (congrArg WestReading west_reverse_count) Corners.Seams.reading

/-- The actual first Arc occurrence reads its same retained initial reference phase. -/
private theorem phase_first (index : Fin count) (first : index.val = 0) :
    Path.value (phaseEdges.get index) 1 0 = BoundaryWord.middle.value := by
  rewrite [phase_edge_original]
  exact BoundaryWord.forward.edge_first_value (entry index) first

/-- The actual final Arc occurrence reads its same retained terminal reference phase. -/
private theorem phase_last (index : Fin count) (last : index.val + 1 = count) :
    Path.value (phaseEdges.get index) 1 1 = BoundaryWord.forward.terminal.value := by
  rewrite [phase_edge_original]
  apply BoundaryWord.forward.edge_last_value (entry index)
  exact last.trans BoundaryWord.forwardOriginal.count.property

/-- The same ordered original Arc occurrences retain their genuine common endpoint value. -/
private theorem phase_meets (first last : Fin count) (adjacent : first.val + 1 = last.val) :
    Path.value (phaseEdges.get first) 1 1 = Path.value (phaseEdges.get last) 1 0 := by
  rewrite [phase_edge_original, phase_edge_original]
  exact BoundaryWord.forward.edge_meets (entry first) (entry last) adjacent

/-- A saved bottom strip edge reads the complete original connector at its same initial Arc phase. -/
private theorem bottom_product (jump : Fin 2) (index : Fin count) (time : Rational) :
    Path.value (((whole.get jump).get index).edges 0) 1 time =
      Path.value (phaseEdges.get index) 1 0 *
        physicalPoint false (connectorSides.get jump) (⟨time, 0⟩ : Canonical) := by
  have actual := ((whole.get jump).get index).value 0 time
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [parameters.1, parameters.2.1, Cycle.bottom_parameter] at actual
  exact actual.trans (value jump index (⟨time, 0⟩ : Canonical))

/-- A saved reflected top reads the same complete connector at its genuine terminal Arc phase. -/
private theorem top_product (jump : Fin 2) (index : Fin count) (time : Rational) :
    Path.value (((whole.get jump).get index).edges 2) 1 (1 - time) =
      Path.value (phaseEdges.get index) 1 1 *
        physicalPoint false (connectorSides.get jump) (⟨time, 0⟩ : Canonical) := by
  have actual := ((whole.get jump).get index).value 2 (1 - time)
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [parameters.2.2.2.2.1, parameters.2.2.2.2.2.1, Cycle.reflected_top_parameter] at actual
  exact actual.trans (value jump index (⟨time, 1⟩ : Canonical))

/-- True Arc incidence identifies the complete reflected top with the next retained bottom connector. -/
private theorem horizontal_meets (jump : Fin 2) (first last : Fin count)
    (adjacent : first.val + 1 = last.val) (time : Rational) :
    Path.value (((whole.get jump).get last).edges 0) 1 time =
      Path.value (((whole.get jump).get first).edges 2) 1 (1 - time) := by
  rewrite [bottom_product, top_product]
  exact congrArg (fun phase : Pair Rational 1 =>
    phase * physicalPoint false (connectorSides.get jump) (⟨time, 0⟩ : Canonical))
    (phase_meets first last adjacent).symm

/-- Independent adjacent horizontal scans retain inverse complete turns from their true reflected curves. -/
private theorem horizontal_turns (jump : Fin 2) (first last : Fin count)
    (adjacent : first.val + 1 = last.val) :
    (((whole.get jump).get last).comparisons.get 0).traversal.turn =
      (((whole.get jump).get first).comparisons.get 2).traversal.turn.inverse := by
  let before := ((whole.get jump).get first).comparisons.get 2
  let after := ((whole.get jump).get last).comparisons.get 0
  have firstLower := before.start_eq.trans (((whole.get jump).get first).unit 2).1
  have firstUpper := before.stop_eq.trans (((whole.get jump).get first).unit 2).2
  have lastLower := after.start_eq.trans (((whole.get jump).get last).unit 0).1
  have lastUpper := after.stop_eq.trans (((whole.get jump).get last).unit 0).2
  apply before.turn_eq_inverse_of_reflected_scale after 1 (fun _ => 1)
    (by rewrite [lastLower, firstUpper]; decide)
    (by rewrite [lastUpper, firstLower]; decide) (fun _ _ => by decide)
  intro time _inside
  apply (horizontal_meets jump first last adjacent time).trans
  apply Pair.ext
  all_goals change _ = 1 * _
  all_goals ring1

/-- The same independent horizontal scanners negate their actual cut crossings and raw readings. -/
private theorem horizontal_crossings (jump : Fin 2) (first last : Fin count)
    (adjacent : first.val + 1 = last.val) :
    (((whole.get jump).get last).comparisons.get 0).traversal.crossings =
      -(((whole.get jump).get first).comparisons.get 2).traversal.crossings ∧
    (((whole.get jump).get last).edges 0).doubledWinding =
      -(((whole.get jump).get first).edges 2).doubledWinding := by
  let before := ((whole.get jump).get first).comparisons.get 2
  let after := ((whole.get jump).get last).comparisons.get 0
  have firstLower := before.start_eq.trans (((whole.get jump).get first).unit 2).1
  have firstUpper := before.stop_eq.trans (((whole.get jump).get first).unit 2).2
  have lastLower := after.start_eq.trans (((whole.get jump).get last).unit 0).1
  have lastUpper := after.stop_eq.trans (((whole.get jump).get last).unit 0).2
  have initial : 1 - after.interval.lower = before.interval.upper := by rewrite [lastLower, firstUpper]; decide
  have terminal : 1 - after.interval.upper = before.interval.lower := by rewrite [lastUpper, firstLower]; decide
  have scaled (time : Rational) (_inside : after.interval.Contains time) :
      Path.value (((whole.get jump).get last).edges 0) 1 time =
        Pair.scale 1 (Path.value (((whole.get jump).get first).edges 2) 1 (1 - time)) := by
    apply (horizontal_meets jump first last adjacent time).trans
    apply Pair.ext
    all_goals change _ = 1 * _
    all_goals ring1
  exact ⟨before.crossings_eq_neg_of_reflected_scale after 1 (fun _ => 1)
      initial terminal (fun _ _ => by decide) scaled,
    before.raw_eq_neg_of_reflected_scale after 1 (fun _ => 1)
      initial terminal (fun _ _ => by decide) scaled⟩

/-- Every saved first horizontal boundary keeps its complete actual initial phase action. -/
private theorem first_product (jump : Fin 2) (index : Fin count) (first : index.val = 0) (time : Rational) :
    Path.value (((whole.get jump).get index).edges 0) 1 time = BoundaryWord.middle.value *
      physicalPoint false (connectorSides.get jump) (⟨time, 0⟩ : Canonical) := by
  rewrite [bottom_product, phase_first index first]
  rfl

/-- Every saved last horizontal boundary keeps its complete actual terminal phase action. -/
private theorem last_product (jump : Fin 2) (index : Fin count) (last : index.val + 1 = count) (time : Rational) :
    Path.value (((whole.get jump).get index).edges 2) 1 (1 - time) = BoundaryWord.forward.terminal.value *
      physicalPoint false (connectorSides.get jump) (⟨time, 0⟩ : Canonical) := by
  rewrite [top_product, phase_last index last]
  rfl

/-- The original filled strip bank derives its complete finite oriented four-boundary residual.

Every occurrence retains its own actual grid filling and independent scans.
Only their already proved local filling relation is folded in original
Arc order; both endpoint connector inventories remain explicit.
-/
private theorem oriented_turn (jump : Fin 2) :
    Lifted.compose (Lifted.sum common.positive
      (fun index => (((whole.get jump).get index).comparisons.get 0).traversal.turn) (List.ofFn id))
      (Lifted.compose (Lifted.sum common.positive
        (fun index => (((whole.get jump).get index).comparisons.get 1).traversal.turn) (List.ofFn id))
        (Lifted.sum common.positive
          (fun index => (((whole.get jump).get index).comparisons.get 2).traversal.turn) (List.ofFn id))) =
      Lifted.sum common.positive
        (fun index => (((whole.get jump).get index).comparisons.get 3).traversal.turn) (List.ofFn id) := by
  let bottom := fun index : Fin count => (((whole.get jump).get index).comparisons.get 0).traversal.turn
  let right := fun index : Fin count => (((whole.get jump).get index).comparisons.get 1).traversal.turn
  let top := fun index : Fin count => (((whole.get jump).get index).comparisons.get 2).traversal.turn
  let raw := fun index : Fin count => (((whole.get jump).get index).comparisons.get 3).traversal.turn
  have all := Lifted.sum_congr common.positive (List.ofFn id)
    (fun index => Lifted.compose (bottom index) (Lifted.compose (right index) (top index))) raw
      (fun index _member => connector_turn jump index)
  have inner := Lifted.sum_compose common.positive right top (List.ofFn id)
  have outer := Lifted.sum_compose common.positive bottom
    (fun index => Lifted.compose (right index) (top index)) (List.ofFn id)
  exact (outer.trans (congrArg
    (Lifted.compose (Lifted.sum common.positive bottom (List.ofFn id))) inner)).symm.trans all

/-- The true terminal Arc ray is the same retained native positive first-axis endpoint. -/
private theorem phase_end : BoundaryWord.forward.terminal.value = (⟨1, 0⟩ : Pair Rational 1) := by
  have native := Endpoints.initial_value 0
  rewrite [Endpoints.point_value] at native
  have actual := (congrArg Direction.value BoundaryWord.terminal).trans
    ((congrArg Direction.value BoundaryWord.initial_phase).trans native)
  exact actual.trans (by decide)

/-- The actual phase word is nonempty because its true initial and final normalized rays are distinct. -/
private theorem count_positive : 0 < count := by
  have nonempty : (BoundaryWord.arcs.forward.get BoundaryWord.seamCell).entries ≠ [] := by
    intro empty
    have collapsed : Lifted.sum common.positive id
        (BoundaryWord.arcs.forward.get BoundaryWord.seamCell).entries = Lifted.zero common.positive :=
      congrArg (Lifted.sum common.positive id) empty
    have actual := BoundaryWord.forward.terminal_eq.trans
      (congrArg (fun turn : Lifted (1 : Rational) =>
        Direction.multiply common.positive BoundaryWord.middle turn.direction) collapsed)
    have same := congrArg Direction.value (actual.trans (Direction.multiply_one common.positive _))
    rewrite [phase_end, east_phase] at same
    exact (by decide : (⟨1, 0⟩ : Pair Rational 1) ≠ Direction.normalizedPair (⟨1, -2⟩ : Pair Rational 1)) same
  have length : 0 < (BoundaryWord.arcs.forward.get BoundaryWord.seamCell).entries.length := by
    cases original : (BoundaryWord.arcs.forward.get BoundaryWord.seamCell).entries with
    | nil => exact False.elim (nonempty original)
    | cons head tail => exact Nat.succ_pos _
  change 0 < BoundaryWord.forwardOriginal.count.val
  exact Eq.mpr (congrArg (fun length : Nat => 0 < length) BoundaryWord.forwardOriginal.count.property) length

/-- Retain the actual number of internal Arc meetings without changing the original word. -/
private def internalCount : Nat := count - 1

/-- The genuine nonempty phase spine has exactly its internal meetings plus one boundary occurrence. -/
private theorem internal_length : internalCount + 1 = count := by
  have positive := count_positive
  change count - 1 + 1 = count
  omega0

/-- Read the original first bounded Arc occurrence using the genuine retained length equation. -/
private def firstIndex : Fin count := Fin.cast internal_length (0 : Fin (internalCount + 1))

/-- Read the original final bounded Arc occurrence through that same retained length equation. -/
private def lastIndex : Fin count := Fin.cast internal_length (Fin.last internalCount)

/-- The first saved boundary position is the actual original zero occurrence. -/
private theorem first_index : firstIndex.val = 0 := rfl

/-- The final saved boundary position is the actual last original occurrence. -/
private theorem last_index : lastIndex.val + 1 = count := internal_length

/-- Read only the full lifted turn of an already retained independent strip scan. -/
public abbrev stripTurn (jump : Fin 2) (index : Fin count) (side : Fin 4) :=
  (((whole.get jump).get index).comparisons.get side).traversal.turn

/-- The actual open horizontal boundary fold retains precisely its first and final connector turns. -/
private theorem horizontal_sum (jump : Fin 2) :
    Lifted.compose (Lifted.sum common.positive (fun index => stripTurn jump index 0) (List.ofFn id))
      (Lifted.sum common.positive (fun index => stripTurn jump index 2) (List.ofFn id)) =
        Lifted.compose (stripTurn jump firstIndex 0) (stripTurn jump lastIndex 2) := by
  let bottom := fun index : Fin (internalCount + 1) => stripTurn jump (Fin.cast internal_length index) 0
  let top := fun index : Fin (internalCount + 1) => stripTurn jump (Fin.cast internal_length index) 2
  have meetings (index : Fin internalCount) : bottom index.succ = (top index.castSucc).inverse :=
    horizontal_turns jump (Fin.cast internal_length index.castSucc)
      (Fin.cast internal_length index.succ) rfl
  have actual := Lifted.sum_open_inverse common.positive bottom top meetings
  have materialized (side : Fin 4) :
      List.ofFn (fun index : Fin (internalCount + 1) => stripTurn jump (Fin.cast internal_length index) side) =
        List.ofFn (fun index : Fin count => stripTurn jump index side) :=
    @OfFn.Basic.ofFn_cast (Lifted (1 : Rational)) (internalCount + 1) count
      internal_length (fun index : Fin count => stripTurn jump index side)
  have ordered (side : Fin 4) :
      Lifted.sum common.positive id (List.ofFn (fun index : Fin count => stripTurn jump index side)) =
        Lifted.sum common.positive (fun index => stripTurn jump index side) (List.ofFn id) := by
    have mapped : (List.ofFn (fun index : Fin count => index)).map (fun index => stripTurn jump index side) =
        List.ofFn (fun index : Fin count => stripTurn jump index side) :=
      OfFn.Basic.map_ofFn
    exact (congrArg (Lifted.sum common.positive id) mapped).symm.trans
      (Lifted.sum_map common.positive id (fun index => stripTurn jump index side) (List.ofFn id))
  change Lifted.compose
    (Lifted.sum common.positive id (List.ofFn bottom)) (Lifted.sum common.positive id (List.ofFn top)) = _ at actual
  have before := congrArg (Lifted.sum common.positive id) (materialized 0)
  have after := congrArg (Lifted.sum common.positive id) (materialized 2)
  have all := (congrArg₂ Lifted.compose (before.trans (ordered 0)) (after.trans (ordered 2))).symm.trans actual
  exact all

/-- The genuine filled strip word retains its two open connector terms against the complete raw reference fold.

All internal horizontal scans cancel through their actual reflected
coordinate curves. The signed right and raw folds remain those same
independent scanners, and neither endpoint connector is discarded.
-/
private theorem oriented_open (jump : Fin 2) :
    Lifted.compose (stripTurn jump firstIndex 0)
      (Lifted.compose (Lifted.sum common.positive (fun index => stripTurn jump index 1) (List.ofFn id))
        (stripTurn jump lastIndex 2)) =
      Lifted.sum common.positive (fun index => stripTurn jump index 3) (List.ofFn id) := by
  let bottom := Lifted.sum common.positive (fun index => stripTurn jump index 0) (List.ofFn id)
  let right := Lifted.sum common.positive (fun index => stripTurn jump index 1) (List.ofFn id)
  let top := Lifted.sum common.positive (fun index => stripTurn jump index 2) (List.ofFn id)
  have actual := oriented_turn jump
  change Lifted.compose bottom (Lifted.compose right top) = _ at actual
  have regroup : Lifted.compose right (Lifted.compose bottom top) =
      Lifted.compose bottom (Lifted.compose right top) := by
    rewrite [← Lifted.compose_assoc right bottom top, Lifted.compose_comm right bottom, Lifted.compose_assoc]
    rfl
  have paired : Lifted.compose bottom top =
      Lifted.compose (stripTurn jump firstIndex 0) (stripTurn jump lastIndex 2) := horizontal_sum jump
  have retained := regroup.trans actual
  rewrite [paired] at retained
  have endpoints : Lifted.compose (stripTurn jump firstIndex 0) (Lifted.compose right (stripTurn jump lastIndex 2)) =
      Lifted.compose right (Lifted.compose (stripTurn jump firstIndex 0) (stripTurn jump lastIndex 2)) := by
    rewrite [← Lifted.compose_assoc, Lifted.compose_comm (stripTurn jump firstIndex 0) right, Lifted.compose_assoc]
    rfl
  exact endpoints.trans retained

open Traces.Sources.Chords.Anchors

/-- Retain the actual positive L1 normalization factor of the original nonunit face phase. -/
private def normalization : Rational := 1 / 3

/-- The same finite phase normalization is strictly positive. -/
private theorem normalization_positive : 0 < normalization := by decide

/-- The retained original initial Arc phase is the normalized actual first-face reference vector. -/
private theorem middle_scale : BoundaryWord.middle.value = Pair.scale normalization (phaseFactors.get 0) := by
  apply east_phase.trans
  rewrite [NativeFrame.phase_value]
  decide

/-- The complete native lower connector keeps its actual face action on the same physical image. -/
public theorem native_bottom (side : Fin 4) (time : Rational) :
    Path.value ((Interpolation.whole false side).edges 0) 1 time =
      phaseFactors.get (Source.face side) * physicalPoint false side (⟨time, 0⟩ : Canonical) := by
  rewrite [Interpolation.bottom_value, Interpolation.point_value]
  rfl

/-- The complete reflected native upper connector keeps its actual face action on the same physical image. -/
public theorem native_top (side : Fin 4) (time : Rational) :
    Path.value ((Interpolation.whole true side).edges 2) 1 (1 - time) =
      phaseFactors.get (Source.face side) * physicalPoint true side (⟨time, 1⟩ : Canonical) := by
  rewrite [Interpolation.top_value, Interpolation.point_value]
  rfl

/-- The original physical incoming incidence retains both actual clearing squares at every parameter. -/
public theorem physical_entering (side : Fin 4) (time : Rational) :
    0 < 1 / enteringRatio side time ∧
    physicalPoint false (Sewing.following side) (⟨time, 0⟩ : Canonical) =
      Pair.scale (1 / enteringRatio side time) (physicalPoint true side (⟨time, 1⟩ : Canonical)) := by
  have retained := entering_scaled side time
  rewrite [side_bottom_image, corner_top_image, ← side_coordinates] at retained
  exact retained

/-- Every first strip boundary keeps the actual normalized nontrivial phase action on its full physical connector. -/
private theorem first_action (jump : Fin 2) (time : Rational) :
    Path.value (((whole.get jump).get firstIndex).edges 0) 1 time =
      Pair.scale normalization
        (phaseFactors.get 0 * physicalPoint false (connectorSides.get jump) (⟨time, 0⟩ : Canonical)) := by
  rewrite [first_product jump firstIndex first_index time, middle_scale, Pair.scale_mul]
  rfl

/-- Every final reflected strip boundary keeps the actual unit-phase full physical connector. -/
private theorem last_action (jump : Fin 2) (time : Rational) :
    Path.value (((whole.get jump).get lastIndex).edges 2) 1 (1 - time) =
      physicalPoint false (connectorSides.get jump) (⟨time, 0⟩ : Canonical) := by
  rewrite [last_product jump lastIndex last_index time, phase_end]
  apply Pair.ext
  all_goals dsimp only [Pair.mul_re, Pair.mul_im]
  all_goals ring1

/-- The west strip's true first connector is the positive normalization of the same retained next-side connector. -/
private theorem west_first (time : Rational) :
    Path.value (((whole.get 0).get firstIndex).edges 0) 1 time =
      Pair.scale normalization (Path.value ((Interpolation.whole false 2).edges 0) 1 time) := by
  rewrite [first_action, native_bottom, Endpoints.face_value]
  rfl

/-- The west strip's true final connector keeps the actual preceding corner and both original clearing squares. -/
private theorem west_last (time : Rational) :
    0 < 1 / enteringRatio 1 time ∧
    Path.value (((whole.get 0).get lastIndex).edges 2) 1 (1 - time) =
      Pair.scale (1 / enteringRatio 1 time)
        (Path.value ((Interpolation.whole true 1).edges 2) 1 (1 - time)) := by
  have retained := physical_entering 1 time
  refine ⟨retained.1, ?_⟩
  rewrite [last_action, native_top, Endpoints.face_value]
  change physicalPoint false 2 (⟨time, 0⟩ : Canonical) =
    Pair.scale (1 / enteringRatio 1 time)
      (phaseFactors.get 1 * physicalPoint true 1 (⟨time, 1⟩ : Canonical))
  rewrite [phase_one]
  apply retained.2.trans
  apply congrArg (Pair.scale (1 / enteringRatio 1 time))
  apply Pair.ext
  all_goals dsimp only [Pair.mul_re, Pair.mul_im]
  all_goals ring1

/-- The east strip's true initial connector keeps the actual preceding nontrivial face and positive clearing ratio. -/
private theorem east_first (time : Rational) :
    0 < normalization * (1 / enteringRatio 3 time) ∧
    Path.value (((whole.get 1).get firstIndex).edges 0) 1 time =
      Pair.scale (normalization * (1 / enteringRatio 3 time))
        (Path.value ((Interpolation.whole true 3).edges 2) 1 (1 - time)) := by
  have retained := physical_entering 3 time
  refine ⟨mul_pos_direct normalization_positive retained.1, ?_⟩
  rewrite [first_action, native_top, Endpoints.face_value]
  change Pair.scale normalization (phaseFactors.get 0 * physicalPoint false 0 (⟨time, 0⟩ : Canonical)) = _
  have moved := congrArg (fun value : Pair Rational 1 => Pair.scale normalization (phaseFactors.get 0 * value))
    retained.2
  exact moved.trans ((congrArg (Pair.scale normalization) (Pair.mul_scale _ _ _)).trans (Pair.scale_scale _ _ _))

/-- The east strip's final reflected connector is the same actual following native side connector. -/
private theorem east_last (time : Rational) :
    Path.value (((whole.get 1).get lastIndex).edges 2) 1 (1 - time) =
      Path.value ((Interpolation.whole false 0).edges 0) 1 time := by
  rewrite [last_action, native_bottom, Endpoints.face_value]
  change physicalPoint false 0 (⟨time, 0⟩ : Canonical) =
    phaseFactors.get 1 * physicalPoint false 0 (⟨time, 0⟩ : Canonical)
  rewrite [phase_one]
  apply Pair.ext
  all_goals dsimp only [Pair.mul_re, Pair.mul_im]
  all_goals ring1

/-- Each retained native whole scan keeps both original unit-interval endpoints. -/
public theorem native_unit (kind : Bool) (side edge : Fin 4) :
    ((Interpolation.whole kind side).comparisons.get edge).interval.lower = 0 ∧
      ((Interpolation.whole kind side).comparisons.get edge).interval.upper = 1 :=
  ⟨((Interpolation.whole kind side).comparisons.get edge).start_eq.trans
      ((Interpolation.whole kind side).unit edge).1,
   ((Interpolation.whole kind side).comparisons.get edge).stop_eq.trans
      ((Interpolation.whole kind side).unit edge).2⟩

/-- Each retained strip scan keeps both original unit-interval endpoints. -/
private theorem strip_unit (jump : Fin 2) (index : Fin count) (edge : Fin 4) :
    (((whole.get jump).get index).comparisons.get edge).interval.lower = 0 ∧
      (((whole.get jump).get index).comparisons.get edge).interval.upper = 1 :=
  ⟨(((whole.get jump).get index).comparisons.get edge).start_eq.trans
      (((whole.get jump).get index).unit edge).1,
   (((whole.get jump).get index).comparisons.get edge).stop_eq.trans
      (((whole.get jump).get index).unit edge).2⟩

/-- The two original west initial connector scans retain the same full turn under true positive normalization. -/
private theorem west_first_turn : stripTurn 0 firstIndex 0 =
    ((Interpolation.whole false 2).comparisons.get 0).traversal.turn := by
  let before := (Interpolation.whole false 2).comparisons.get 0
  let after := ((whole.get 0).get firstIndex).comparisons.get 0
  have intervals : before.interval = after.interval :=
    (Traces.Sources.interval_original before.interval.valid (native_unit false 2 0).1 (native_unit false 2 0).2).trans
      (Traces.Sources.interval_original after.interval.valid
        (strip_unit 0 firstIndex 0).1 (strip_unit 0 firstIndex 0).2).symm
  exact before.turn_eq_of_positive_scale after intervals (fun _ => normalization)
    (fun _ _ => normalization_positive) (fun time _ => west_first time)

/-- The two original west final connector scans retain the same full turn with both clearing factors. -/
private theorem west_last_turn : stripTurn 0 lastIndex 2 =
    ((Interpolation.whole true 1).comparisons.get 2).traversal.turn := by
  let before := (Interpolation.whole true 1).comparisons.get 2
  let after := ((whole.get 0).get lastIndex).comparisons.get 2
  have intervals : before.interval = after.interval :=
    (Traces.Sources.interval_original before.interval.valid (native_unit true 1 2).1 (native_unit true 1 2).2).trans
      (Traces.Sources.interval_original after.interval.valid
        (strip_unit 0 lastIndex 2).1 (strip_unit 0 lastIndex 2).2).symm
  apply before.turn_eq_of_positive_scale after intervals (fun time => 1 / enteringRatio 1 (1 - time))
    (fun time _ => (west_last (1 - time)).1)
  intro time _inside
  have actual := (west_last (1 - time)).2
  have reflected : 1 - (1 - time) = time := by ring1
  rewrite [reflected] at actual
  exact actual

/-- The east strip's initial scan is the genuine inverse full turn of its retained preceding corner connector. -/
private theorem east_first_turn : stripTurn 1 firstIndex 0 =
    ((Interpolation.whole true 3).comparisons.get 2).traversal.turn.inverse := by
  let before := (Interpolation.whole true 3).comparisons.get 2
  let after := ((whole.get 1).get firstIndex).comparisons.get 0
  have initial : 1 - after.interval.lower = before.interval.upper := by
    rewrite [(strip_unit 1 firstIndex 0).1, (native_unit true 3 2).2]
    decide
  have terminal : 1 - after.interval.upper = before.interval.lower := by
    rewrite [(strip_unit 1 firstIndex 0).2, (native_unit true 3 2).1]
    decide
  exact before.turn_eq_inverse_of_reflected_scale after 1
    (fun time => normalization * (1 / enteringRatio 3 time)) initial terminal
    (fun time _ => (east_first time).1) (fun time _ => (east_first time).2)

/-- The east strip's final scan is the genuine inverse full turn of its retained following side connector. -/
private theorem east_last_turn : stripTurn 1 lastIndex 2 =
    ((Interpolation.whole false 0).comparisons.get 0).traversal.turn.inverse := by
  let before := (Interpolation.whole false 0).comparisons.get 0
  let after := ((whole.get 1).get lastIndex).comparisons.get 2
  have initial : 1 - after.interval.lower = before.interval.upper := by
    rewrite [(strip_unit 1 lastIndex 2).1, (native_unit false 0 0).2]
    decide
  have terminal : 1 - after.interval.upper = before.interval.lower := by
    rewrite [(strip_unit 1 lastIndex 2).2, (native_unit false 0 0).1]
    decide
  apply before.turn_eq_inverse_of_reflected_scale after 1 (fun _ => 1) initial terminal
    (fun _ _ => by decide)
  intro time _inside
  have actual := east_last (1 - time)
  have reflected : 1 - (1 - time) = time := by ring1
  rewrite [reflected] at actual
  apply actual.trans
  apply Pair.ext
  all_goals change _ = 1 * _
  all_goals ring1

/-- The west strip retains the exact native side/corner endpoint connectors against its actual raw reference fold. -/
public theorem west_oriented :
    Lifted.compose ((Interpolation.whole false 2).comparisons.get 0).traversal.turn
      (Lifted.compose (Lifted.sum common.positive (fun index => stripTurn 0 index 1) (List.ofFn id))
        ((Interpolation.whole true 1).comparisons.get 2).traversal.turn) =
      Lifted.sum common.positive (fun index => stripTurn 0 index 3) (List.ofFn id) := by
  have actual := oriented_open 0
  rewrite [west_first_turn, west_last_turn] at actual
  exact actual

/-- The east strip retains both genuine inverse endpoint connectors against its own actual raw reference fold. -/
public theorem east_oriented :
    Lifted.compose ((Interpolation.whole true 3).comparisons.get 2).traversal.turn.inverse
      (Lifted.compose (Lifted.sum common.positive (fun index => stripTurn 1 index 1) (List.ofFn id))
        ((Interpolation.whole false 0).comparisons.get 0).traversal.turn.inverse) =
      Lifted.sum common.positive (fun index => stripTurn 1 index 3) (List.ofFn id) := by
  have actual := oriented_open 1
  rewrite [east_first_turn, east_last_turn] at actual
  exact actual

end Jacobian.Boundary.SurfaceReference.NativeFrame.Interpolation.Strips

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
