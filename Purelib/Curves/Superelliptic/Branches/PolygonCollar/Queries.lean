module

import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Basic
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
import Purelib.Curves.Superelliptic.Branches.Punctures
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.Polygon
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Stability
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Box.Interior
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Polynomial.Winding.Polygon.Coordinate.Homotopy
import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets
import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets.Exterior
import Purelib.Polynomial.Winding.Polygon.Coordinate.Ray.Word
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Tactic.Ring

/-!
# Retained inner-boundary query preparation

One stored inner word, direction bank and positive common width supply every
left and right query. The separated collar builder returns those same caches
with its original geometric collar and quantitative inner-edge clearance.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin.Product
open Purelib.Data.List (at_cast)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles.PolygonStokes (BoundaryCycleDecomposition)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Framed (ChartDomains)

variable {capSquare : Purelib.Geometry.Rational.Box}

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare} {path : ParameterPath overlaps requested}

namespace Collar

open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon
open Purelib.Data.Gaussian

section

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Winding.Polygon
open Purelib.Geometry.Rational.Polygon.Boundary
  (NonneighborBound directions_forward point offset_chord_disjoint)

/-- The original anchored inner word, one retained corner-direction bank and their computed common query width.

The word keeps its exact identity to the collar's original label order.
Every direction retains those same neighboring labels, and the positive
width is exactly the existing width request paid by the supplied inner
clearance. All fields refer to that original collar and retained clearance.
-/
abbrev InnerQueries (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar) : Type 1 :=
  (vertices : {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) //
    values = innerWord polygon collar ∧
      Boundary.Embedded (Nat.zero_lt_succ (collar.count - 3 + 2))
        (fun index => collar.inner (values index))}) ×
  (bank : DependentVector (fun index => Affine.Segment.ForwardDirection
    (collar.inner (vertices.val (Predecessor.cyclicPredecessor (Nat.zero_lt_succ (collar.count - 3 + 2)) index)))
    (collar.inner (vertices.val index))
    (collar.inner (vertices.val (Successor.cyclicSuccessor (Nat.zero_lt_succ (collar.count - 3 + 2)) index))))) ×
  {width : Fraction.Rational // 0 < width ∧ width = Rational.Polygon.Collar.widthRequest
    (Nat.zero_lt_succ (collar.count - 3 + 2)) (fun index => collar.inner (vertices.val index))
    (fun index => (bank.get index).val) clearance.val}

/-- Prepare the original inner word and its common-width query data once from the retained collar.

The actual inner embedding constructs the direction bank internally.
One word and one common width are stored with those directions; all later
query readers consume that same word, bank, width and inner-coordinate cache.
-/
def prepareInnerQueries (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (embedded : InnerEmbedded polygon collar)
    (clearance : InnerClearance polygon collar) : InnerQueries polygon collar clearance := by
  let count := collar.count - 3 + 3
  have positive : 0 < count := Nat.zero_lt_succ (collar.count - 3 + 2)
  let vertices := innerWord polygon collar
  let coordinates : Fin count → Canonical := fun index => collar.inner (vertices index)
  have wordEmbedded := embedded.word polygon collar
  let bank := Boundary.Embedded.cornerDirections
    (count := count) (positive := positive) (coordinates := coordinates) wordEmbedded
  let width := Rational.Polygon.Collar.widthRequest (count := count) positive
    coordinates (fun index => (bank.get index).val) clearance.val
  exact ⟨⟨vertices, rfl, wordEmbedded⟩, bank,
    ⟨width, Rational.Polygon.Collar.widthRequest_positive _ _ _ clearance.property.1
    (directions_forward (fun index => bank.get index)), rfl⟩⟩

namespace InnerQueries

/-- Read the same stored original inner word from its query preparation. -/
abbrev word (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) := prepared.1.val

/-- The retained query word is the same original anchored inner word of its collar. -/
theorem word_eq (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) :
    prepared.word polygon collar clearance = innerWord polygon collar := prepared.1.property.1

/-- The stored original query word retains the embedding used to prepare its directions. -/
theorem embedded (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) :
    Boundary.Embedded (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (prepared.word polygon collar clearance index)) := prepared.1.property.2

/-- Read the stored corner directions at their same retained word positions. -/
abbrev directions (polygon : Polygon path) {outerDirections : polygon.CornerDirections}
    (collar : Collar polygon outerDirections) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) := prepared.2.1

/-- Read the one retained width shared by every prepared inner query. -/
abbrev width (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) : Fraction.Rational := prepared.2.2.val

/-- The same prepared query width is strictly positive. -/
theorem width_positive (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) : 0 < prepared.width polygon collar clearance :=
  prepared.2.2.property.1

/-- The stored width pays the original common request on the same word and direction bank. -/
theorem width_eq (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) : prepared.width polygon collar clearance =
    Rational.Polygon.Collar.widthRequest (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (prepared.word polygon collar clearance index))
      (fun index => ((prepared.directions polygon collar clearance).get index).val) clearance.val :=
  prepared.2.2.property.2

/-- The original inner clearance bounds every nonneighboring edge of the same stored query word. -/
theorem nonneighbor_bound (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) :
    NonneighborBound (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (prepared.word polygon collar clearance index)) clearance.val :=
  Eq.mpr (congrArg (fun values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) =>
    NonneighborBound (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (values index)) clearance.val) prepared.1.property.1) (clearance.word polygon collar)

/-- Read the right query at an original word position from the same stored width and direction. -/
def right (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (index : Fin (collar.count - 3 + 3)) : Canonical :=
  Rational.Polygon.Collar.point (collar.inner (prepared.word polygon collar clearance index))
    ((prepared.directions polygon collar clearance).get index).val (prepared.width polygon collar clearance)

/-- Read the left query using the opposite view of that same stored direction and common width. -/
def left (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (index : Fin (collar.count - 3 + 3)) : Canonical :=
  Rational.Polygon.Collar.point (collar.inner (prepared.word polygon collar clearance index))
    (-((prepared.directions polygon collar clearance).get index).val) (prepared.width polygon collar clearance)

/-- The right reader uses the same stored word position, direction and common width. -/
theorem right_read (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (index : Fin (collar.count - 3 + 3)) :
    prepared.right polygon collar clearance index =
      Rational.Polygon.Collar.point (collar.inner (prepared.word polygon collar clearance index))
        ((prepared.directions polygon collar clearance).get index).val (prepared.width polygon collar clearance) := by
  unfold right
  rfl

/-- The left reader negates that same stored direction while retaining its word position and width. -/
theorem left_read (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (index : Fin (collar.count - 3 + 3)) :
    prepared.left polygon collar clearance index =
      Rational.Polygon.Collar.point (collar.inner (prepared.word polygon collar clearance index))
        (-((prepared.directions polygon collar clearance).get index).val)
        (prepared.width polygon collar clearance) := by
  unfold left
  rfl

/-- Both query chords between consecutive stored positions miss every original closed inner edge.

The same retained width pays every vertex and edge request. The original
inner floor and direction bank therefore exclude source, neighboring and
nonneighboring edges at every independent pair of unit parameters.
-/
theorem disjoint (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (selected edge : Fin (collar.count - 3 + 3))
    (sourceTime queryTime : Fraction.Rational) (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1)
    (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    (point (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (prepared.word polygon collar clearance index)) edge sourceTime ≠
        Affine.line (prepared.right polygon collar clearance selected)
          (prepared.right polygon collar clearance
            (Successor.cyclicSuccessor (Nat.zero_lt_succ (collar.count - 3 + 2)) selected) -
              prepared.right polygon collar clearance selected) queryTime) ∧
    (point (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (prepared.word polygon collar clearance index)) edge sourceTime ≠
        Affine.line (prepared.left polygon collar clearance selected)
          (prepared.left polygon collar clearance
            (Successor.cyclicSuccessor (Nat.zero_lt_succ (collar.count - 3 + 2)) selected) -
              prepared.left polygon collar clearance selected) queryTime) := by
  let values := prepared.word polygon collar clearance
  let bank := prepared.directions polygon collar clearance
  have vertexPaid (index : Fin (collar.count - 3 + 3)) : prepared.width polygon collar clearance ≤
      Rational.Polygon.Collar.displacementRequest (bank.get index).val clearance.val :=
    (prepared.width_eq polygon collar clearance).trans_le
      (Rational.Polygon.Collar.widthRequest_le_displacement _ _ _ _ index)
  have edgePaid (index : Fin (collar.count - 3 + 3)) : prepared.width polygon collar clearance ≤
      Rational.Polygon.Collar.edgeRequest (collar.inner (values index))
        (collar.inner (values (Successor.cyclicSuccessor (Nat.zero_lt_succ (collar.count - 3 + 2)) index)))
        (bank.get index).val
        (bank.get (Successor.cyclicSuccessor (Nat.zero_lt_succ (collar.count - 3 + 2)) index)).val :=
    (prepared.width_eq polygon collar clearance).trans_le
      (Rational.Polygon.Collar.widthRequest_le_edge _ _ _ _ index)
  unfold right left
  exact offset_chord_disjoint (fun index => bank.get index)
    clearance.val clearance.property.1 (prepared.nonneighbor_bound polygon collar clearance)
    (prepared.width_positive polygon collar clearance) vertexPaid edgePaid selected edge sourceTime queryTime
    sourceUnit queryUnit

/-- Every stored right query has the same whole-word winding, and likewise every stored left query.

The common-width theorem consumes the retained bank and the transported
original floor. Scalar congruence transports its computed request to the
stored width without simplifying beneath the boundary-edge function.
-/
theorem winding_eq (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (first last : Fin (collar.count - 3 + 3)) :
    (((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (prepared.right polygon collar clearance last))
        (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum =
      ((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate (prepared.right polygon collar clearance first))
          (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum) ∧
    (((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (prepared.left polygon collar clearance last))
        (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum =
      ((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate (prepared.left polygon collar clearance first))
          (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum) := by
  let values := prepared.word polygon collar clearance
  let bank := prepared.directions polygon collar clearance
  let rightSum (width : Fraction.Rational) (index : Fin (collar.count - 3 + 3)) : Int :=
    ((Stokes.VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
      (Rational.Polygon.Collar.point (collar.inner (values index)) (bank.get index).val width))
      (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum
  let leftSum (width : Fraction.Rational) (index : Fin (collar.count - 3 + 3)) : Int :=
    ((Stokes.VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
      (Rational.Polygon.Collar.point (collar.inner (values index)) (-(bank.get index).val) width))
      (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum
  let request := Rational.Polygon.Collar.widthRequest (Nat.zero_lt_succ (collar.count - 3 + 2))
    (fun index => collar.inner (values index)) (fun index => (bank.get index).val) clearance.val
  have same : prepared.width polygon collar clearance = request := prepared.width_eq polygon collar clearance
  have common : rightSum request last = rightSum request first ∧ leftSum request last = leftSum request first :=
    Coordinate.vertexWordSum_offsets_eq values (fun index => collar.inner index) (fun index => bank.get index)
      clearance.val clearance.property.1 (prepared.nonneighbor_bound polygon collar clearance) first last
  unfold right left
  exact ⟨(congrArg (fun width => rightSum width last) same).trans
      (common.1.trans (congrArg (fun width => rightSum width first) same).symm),
    (congrArg (fun width => leftSum width last) same).trans
      (common.2.trans (congrArg (fun width => leftSum width first) same).symm)⟩

/-- Every smaller positive width has the same side windings as these original stored queries.

The same retained word, directions and inner floor pay the radial query
comparison. The numerical width is only a comparison parameter; the
prepared query data and its original common width remain fixed.
-/
theorem winding_eq_of_width (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) {width : Fraction.Rational} (positive : 0 < width)
    (paid : width ≤ prepared.width polygon collar clearance) (vertex : Fin (collar.count - 3 + 3)) :
    (((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate
        (Rational.Polygon.Collar.point (collar.inner (prepared.word polygon collar clearance vertex))
          ((prepared.directions polygon collar clearance).get vertex).val width))
        (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum =
      ((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate (prepared.right polygon collar clearance vertex))
          (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum) ∧
    (((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate
        (Rational.Polygon.Collar.point (collar.inner (prepared.word polygon collar clearance vertex))
          (-((prepared.directions polygon collar clearance).get vertex).val) width))
        (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum =
      ((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate (prepared.left polygon collar clearance vertex))
          (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum) := by
  have originalPaid : prepared.width polygon collar clearance ≤ Rational.Polygon.Collar.widthRequest
      (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (prepared.word polygon collar clearance index))
      (fun index => ((prepared.directions polygon collar clearance).get index).val) clearance.val := by
    rewrite [prepared.width_eq polygon collar clearance]
    exact Basic.le_refl _
  have compared := Coordinate.vertexWordSum_offset_widths_eq
    (prepared.word polygon collar clearance) (fun index => collar.inner index)
    (fun index => (prepared.directions polygon collar clearance).get index)
    clearance.val clearance.property.1 (prepared.nonneighbor_bound polygon collar clearance)
    (prepared.width_positive polygon collar clearance) positive originalPaid
    (Basic.le_trans _ _ _ paid originalPaid) vertex
  unfold right left
  exact compared

/-- The stored original left queries have winding exactly four more than their paired right queries.

The retained word embedding and inner floor supply the isolated crossing
comparison internally. Every query uses the same stored direction bank and
width; no new geometric evidence or numerical preparation is required.
-/
theorem sides_difference (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (vertex : Fin (collar.count - 3 + 3)) :
    ((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (prepared.left polygon collar clearance vertex))
        (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum =
      ((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate (prepared.right polygon collar clearance vertex))
          (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum + 4 := by
  have paid : prepared.width polygon collar clearance ≤ Rational.Polygon.Collar.widthRequest
      (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (prepared.word polygon collar clearance index))
      (fun index => ((prepared.directions polygon collar clearance).get index).val) clearance.val := by
    rewrite [prepared.width_eq polygon collar clearance]
    exact Basic.le_refl _
  have compared := Coordinate.vertexWordSum_offset_sides_difference
    (prepared.word polygon collar clearance) (fun index => collar.inner index)
    (prepared.embedded polygon collar clearance)
    (fun index => (prepared.directions polygon collar clearance).get index)
    clearance.val clearance.property.1 (prepared.nonneighbor_bound polygon collar clearance)
    (prepared.width_positive polygon collar clearance) paid vertex
  unfold right left
  exact compared

/-- The same stored queries have one of the two oriented side-winding pairs.

The original word's embedding and its paid common width determine an
exterior side internally. Its winding is zero, and the opposite side
differs by four. Selecting the positive orientation remains a separate
geometric claim about this same word.
-/
theorem side_pairs (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (vertex : Fin (collar.count - 3 + 3)) :
    let total (query : Canonical) : Int :=
      ((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate query)
          (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum
    (total (prepared.right polygon collar clearance vertex) = 0 ∧
      total (prepared.left polygon collar clearance vertex) = 4) ∨
    (total (prepared.right polygon collar clearance vertex) = -4 ∧
      total (prepared.left polygon collar clearance vertex) = 0) := by
  have paid : prepared.width polygon collar clearance ≤ Rational.Polygon.Collar.widthRequest
      (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (prepared.word polygon collar clearance index))
      (fun index => ((prepared.directions polygon collar clearance).get index).val) clearance.val := by
    rewrite [prepared.width_eq polygon collar clearance]
    exact Basic.le_refl _
  have compared := Coordinate.vertexWordSum_offset_side_pairs
    (prepared.word polygon collar clearance) (fun index => collar.inner index)
    (prepared.embedded polygon collar clearance)
    (fun index => (prepared.directions polygon collar clearance).get index)
    clearance.val clearance.property.1 (prepared.nonneighbor_bound polygon collar clearance)
    (prepared.width_positive polygon collar clearance) paid vertex
  unfold right left
  exact compared

/-- Every closed edge of the retained query word avoids the origin excluded by its original inner cap.

The stored word identity transports the original collar exclusion through
one affine reading. The inner cap, collar and coordinate cache retain
their original owners; no point clearance is recomputed.
-/
theorem origin_off (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (inner : InnerCap overlaps)
    (outside : OutsideInnerCap polygon collar inner) (edge : Fin (collar.count - 3 + 3))
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    Boundary.point (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (prepared.word polygon collar clearance index)) edge time ≠ 0 := by
  have reading := congrArg
    (fun values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) =>
      Boundary.point (Nat.zero_lt_succ (collar.count - 3 + 2))
        (fun index => collar.inner (values index)) edge time) (prepared.word_eq polygon collar clearance)
  intro same
  exact outside.inner_word_avoids_zero polygon collar inner edge time unit (reading.symm.trans same)

/-- The same stored query word reads winding four about its original excluded origin.

Scalar congruence transports the collar's original winding law through
its exact stored word identity. Translation uses the original coordinate
winding law and preserves every ordered boundary occurrence.
-/
theorem origin_winding (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (winding : InnerWordWinding polygon collar) :
    ((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate 0)
        (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum = 4 := by
  have reading := congrArg
    (fun values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) =>
      ((Stokes.VertexWord.boundary values).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate 0)
          (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum)
    (prepared.word_eq polygon collar clearance)
  exact reading.trans (winding.translated_boundary_sum polygon collar)

/-- Every original stored right query has winding zero and every paired left query has winding four.

The original excluded inner cap and winding-four word fix orientation
internally. The same retained embedding, direction bank, positive inner
floor and common width supply the finite ray classification without a new
geometric certificate or another query preparation.
-/
theorem positive_side_pair (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (inner : InnerCap overlaps)
    (outside : OutsideInnerCap polygon collar inner) (winding : InnerWordWinding polygon collar)
    (vertex : Fin (collar.count - 3 + 3)) :
    let total (query : Canonical) : Int :=
      ((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate query)
          (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum
    total (prepared.right polygon collar clearance vertex) = 0 ∧
      total (prepared.left polygon collar clearance vertex) = 4 := by
  let values := prepared.word polygon collar clearance
  let bank := prepared.directions polygon collar clearance
  let total (query : Canonical) : Int := ((Stokes.VertexWord.boundary values).map fun edge =>
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum
  have compared := Coordinate.vertexWordSum_positive_side_pair values (fun index => collar.inner index)
    (prepared.embedded polygon collar clearance) (fun index => bank.get index)
    clearance.val clearance.property.1 (prepared.nonneighbor_bound polygon collar clearance)
    0 (prepared.origin_off polygon collar clearance inner outside)
    (prepared.origin_winding polygon collar clearance winding) vertex
  have same := prepared.width_eq polygon collar clearance
  unfold right left
  exact ⟨(congrArg (fun width => total (Rational.Polygon.Collar.point
      (collar.inner (values vertex)) (bank.get vertex).val width)) same).trans compared.1,
    (congrArg (fun width => total (Rational.Polygon.Collar.point
      (collar.inner (values vertex)) (-(bank.get vertex).val) width)) same).trans compared.2⟩

/-- Every off-boundary query to the retained inner word has winding zero or four.

The original excluded inner cap supplies an off-boundary reference, and
the collar's original winding law fixes its positive orientation. Finite
ray classification uses that same word, embedding, direction bank and
inner floor without requiring a Jordan or filling certificate.
-/
theorem query_eq_zero_or_four (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (inner : InnerCap overlaps)
    (outside : OutsideInnerCap polygon collar inner) (winding : InnerWordWinding polygon collar)
    (query : Canonical)
    (off : ∀ (edge : Fin (collar.count - 3 + 3)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (collar.count - 3 + 2))
        (fun index => collar.inner (prepared.word polygon collar clearance index)) edge time ≠ query) :
    let total (point : Canonical) : Int :=
      ((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate point)
          (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum
    total query = 0 ∨ total query = 4 :=
  Coordinate.vertexWordSum_query_eq_zero_or_four (prepared.word polygon collar clearance)
    (fun index => collar.inner index) (prepared.embedded polygon collar clearance)
    (fun index => (prepared.directions polygon collar clearance).get index)
    clearance.val clearance.property.1 (prepared.nonneighbor_bound polygon collar clearance)
    0 (prepared.origin_off polygon collar clearance inner outside)
    (prepared.origin_winding polygon collar clearance winding) query off

end InnerQueries

end

/-- The original inner-cap, nonneighbor, chart and winding gaps determine the exact finishing tolerance. -/
def separatedTolerance (overlaps : BranchOverlaps cycle start capSquare) {path : ParameterPath overlaps requested}
    {polygon : Polygon path} (inner : InnerCap overlaps) (clearance : polygon.NonneighborClearance) :
    Fraction.Rational :=
  let cap := overlaps.cap
  let outerBound := 2 * cap.radius ^ 2
  let innerBound := 2 * inner.val.radius ^ 2
  let boundaryFloor := overlaps.parameters.lower / 4
  let innerTolerance := Norm.Stability.normGapDistanceSq boundaryFloor innerBound (outerBound + innerBound)
  let chartBox := cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index
  let chartGap := Box.Interior.strictBoxGap cap.box chartBox
  let chartTolerance := (chartGap / 2) ^ 2
  let geometricTolerance := min innerTolerance (min (clearance.val / 4) chartTolerance)
  let windingTolerance := boundaryFloor / 2
  min geometricTolerance windingTolerance

/-- The finishing tolerance preserves the original minimum association and every retained numerical factor. -/
theorem separatedTolerance_eq (overlaps : BranchOverlaps cycle start capSquare)
    {path : ParameterPath overlaps requested}
    {polygon : Polygon path} (inner : InnerCap overlaps) (clearance : polygon.NonneighborClearance) :
    separatedTolerance overlaps inner clearance =
      min (min (Norm.Stability.normGapDistanceSq (overlaps.parameters.lower / 4) (2 * inner.val.radius ^ 2)
          (2 * overlaps.cap.radius ^ 2 + 2 * inner.val.radius ^ 2))
        (min (clearance.val / 4)
          ((Box.Interior.strictBoxGap overlaps.cap.box
            (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index) / 2) ^ 2)))
        ((overlaps.parameters.lower / 4) / 2) := by
  unfold separatedTolerance
  rfl

/-- The original strict gaps and retained positive boundary clearance give a positive finishing tolerance. -/
theorem separatedTolerance_positive (overlaps : BranchOverlaps cycle start capSquare)
    {path : ParameterPath overlaps requested}
    {polygon : Polygon path} (inner : InnerCap overlaps) (clearance : polygon.NonneighborClearance) :
    0 < separatedTolerance overlaps inner clearance := by
  have nonnegative : 0 ≤ 2 * overlaps.cap.radius ^ 2 + 2 * inner.val.radius ^ 2 :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct overlaps.cap.radius))
        (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct inner.val.radius)))
  have innerPositive := Norm.Stability.normGapDistanceSq_positive inner.property.2.2.2 nonnegative
  have edgePositive : 0 < clearance.val / 4 := Field.div_pos_direct clearance.property.1 (by decide)
  have chartPositive : 0 <
      (Box.Interior.strictBoxGap overlaps.cap.box
        (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index) / 2) ^ 2 :=
    Arithmetic.pow_pos_direct
      (Field.div_pos_direct (Box.Interior.strictBoxGap_pos overlaps.cap.strict_neighborhood) (by decide)) 2
  have windingPositive : 0 < (overlaps.parameters.lower / 4) / 2 := Field.div_pos_direct
    (Field.div_pos_direct overlaps.parameters.positive (by decide)) (by decide)
  exact Basic.lt_min (Basic.lt_min innerPositive (Basic.lt_min edgePositive chartPositive)) windingPositive

/-- The same original boundary clearance and paid near-boundary collar prepared for the exact finishing tolerance.

The dependent pair retains both actual values. Its second component uses
that first clearance's exact scalar tolerance, without another boundary
search or a replacement geometric realization.
-/
@[expose] def NearPreparation (polygon : Polygon path) (directions : polygon.CornerDirections)
    (inner : InnerCap overlaps) (ceiling : Fraction.Rational) :=
  (clearance : polygon.NonneighborClearance) ×
    {collar : Collar polygon directions // collar.width ≤ ceiling ∧
      NearBoundary polygon collar (separatedTolerance overlaps inner clearance) ∧
        InnerClose polygon collar (separatedTolerance overlaps inner clearance)}

/-- Prepare the original boundary-clearance bank and near-boundary collar once for their same finishing tolerance.

Both original producers are evaluated into local values before returning
the dependent pair. Every later use reads these exact saved values; the
clearance is not reproduced through a dependent default argument.
-/
def prepareSeparatedNear (overlaps : BranchOverlaps cycle start capSquare)
    (prepared : ParameterPath.Separation overlaps requested)
    (polygon : Polygon prepared.path) (directions : polygon.CornerDirections) (inner : InnerCap overlaps)
    (ceiling : Fraction.Rational) (ceilingPositive : 0 < ceiling) :
    NearPreparation polygon directions inner ceiling :=
  let clearance := polygon.nonneighborClearance directions (prepared.embedded polygon)
  let built := buildNear polygon directions ceiling (separatedTolerance overlaps inner clearance) ceilingPositive
    (separatedTolerance_positive overlaps inner clearance)
  ⟨clearance, built⟩

/-- The original separated collar, its retained inner clearance and its same prepared inner queries.

The result keeps the exact original collar and every geometric and winding
certificate. Its dependent inner-clearance and query values retain that
same realization, without a new record or a different certification family.
-/
@[expose] def SeparatedPreparation (polygon : Polygon path) (directions : polygon.CornerDirections)
    (inner : InnerCap overlaps) (ceiling : Fraction.Rational) : Type 1 :=
  (result : {collar : Collar polygon directions // collar.width ≤ ceiling ∧
    OutsideInnerCap polygon collar inner ∧ NonneighborDisjoint polygon collar ∧
      ChartContains polygon collar ∧ InnerEmbedded polygon collar ∧ InnerWinding polygon collar ∧
        (2 ≤ sheets → InnerWordWinding polygon collar)}) ×
    (clearance : InnerClearance polygon result.val) × InnerQueries polygon result.val clearance

/-- Build the original collar with its separated embedded inner boundary and the same retained winding.

The original separation preparation proves embeddedness internally. The
default near preparation computes one boundary-clearance bank and one
original near-boundary collar at their exact finishing tolerance. A supplied
near preparation retains those same original values. The same directions,
overlap bank, polygon and inner cap remain value arguments. Retained
pointwise offsets construct the winding comparison;
no geometric separation or winding certificate is supplied. The same retained
comparison proves one positive circuit of the reversed inner word for every
sheet count at least two. The result also retains a positive nonneighbor
floor for the same stored inner boundary, derived from that original
clearance and the actual offset maximum without a second pairwise search.
The same result retains one original inner word, its direction bank and a
positive common width for the two sides' query constructions.
-/
def buildSeparated (overlaps : BranchOverlaps cycle start capSquare)
    (prepared : ParameterPath.Separation overlaps requested)
    (polygon : Polygon prepared.path) (directions : polygon.CornerDirections) (inner : InnerCap overlaps)
    (ceiling : Fraction.Rational) (ceilingPositive : 0 < ceiling)
    (near : NearPreparation polygon directions inner ceiling :=
      prepareSeparatedNear overlaps prepared polygon directions inner ceiling ceilingPositive) :
    SeparatedPreparation polygon directions inner ceiling := by
  let clearance := near.1
  let built := near.2
  let cap := overlaps.cap
  let outerBound := 2 * cap.radius ^ 2
  let innerBound := 2 * inner.val.radius ^ 2
  let boundaryFloor := overlaps.parameters.lower / 4
  let innerTolerance := Norm.Stability.normGapDistanceSq boundaryFloor innerBound
    (outerBound + innerBound)
  let chartBox := cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index
  let chartGap := Box.Interior.strictBoxGap cap.box chartBox
  let chartTolerance := (chartGap / 2) ^ 2
  let geometricTolerance := min innerTolerance (min (clearance.val / 4) chartTolerance)
  let windingTolerance := boundaryFloor / 2
  let tolerance := min geometricTolerance windingTolerance
  have toleranceSame : separatedTolerance overlaps inner clearance = tolerance :=
    separatedTolerance_eq overlaps inner clearance
  have nearBound : NearBoundary polygon built.val tolerance :=
    Eq.mp (congrArg (fun value : Fraction.Rational => NearBoundary polygon built.val value) toleranceSame)
      built.property.2.1
  have closeBound : InnerClose polygon built.val tolerance :=
    Eq.mp (congrArg (fun value : Fraction.Rational => InnerClose polygon built.val value) toleranceSame)
      built.property.2.2
  have geometricBound : tolerance ≤ geometricTolerance := Basic.min_le_left _ _
  have outside := outside_inner_of_near polygon built.val inner
    (near_boundary_mono polygon built.val nearBound (geometricBound.trans (Basic.min_le_left _ _)))
  have separated := nonneighbor_disjoint_of_near polygon built.val clearance
    (near_boundary_mono polygon built.val nearBound
      (geometricBound.trans ((Basic.min_le_right _ _).trans (Basic.min_le_left _ _))))
  have chart := chart_contains_of_near polygon built.val
    (near_boundary_mono polygon built.val nearBound
      (geometricBound.trans ((Basic.min_le_right _ _).trans (Basic.min_le_right _ _))))
  have winding := inner_winding_eq polygon built.val
    (inner_close_mono polygon built.val closeBound (Basic.min_le_right _ _))
  let innerFloor := innerClearance polygon directions built.val clearance
    (inner_close_mono polygon built.val closeBound
      (geometricBound.trans ((Basic.min_le_right _ _).trans (Basic.min_le_left _ _))))
  let queries := prepareInnerQueries polygon built.val (inner_embedded polygon built.val separated) innerFloor
  exact ⟨⟨built.val, built.property.1, outside, separated, chart, inner_embedded polygon built.val separated, winding,
    fun _ => winding.word polygon built.val⟩, innerFloor, queries⟩

/-- Final separation certification retains the exact supplied collar without rebuilding its mesh. -/
theorem buildSeparated_collar (overlaps : BranchOverlaps cycle start capSquare)
    (prepared : ParameterPath.Separation overlaps requested) (polygon : Polygon prepared.path)
    (directions : polygon.CornerDirections) (inner : InnerCap overlaps)
    (ceiling : Fraction.Rational) (ceilingPositive : 0 < ceiling)
    (near : NearPreparation polygon directions inner ceiling) :
    (buildSeparated overlaps prepared polygon directions inner ceiling ceilingPositive near).1.val = near.2.val := by
  unfold buildSeparated
  rfl

end Collar

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
