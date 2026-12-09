module

import TestPurelib.Curves.Superelliptic.Grid
import TestPurelib.Curves.Superelliptic.Holes
import TestPurelib.Curves.Superelliptic.Inputs
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.Grid.Frame
import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Overlap
import Purelib.Curves.Superelliptic.Branches.Punctures
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.Holes
import Purelib.Curves.Superelliptic.Branches.Holes.Lift
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions
import Purelib.Curves.Superelliptic.Branches.Polygon
import Purelib.Curves.Superelliptic.Branches.Polygon.Comparison
import Purelib.Curves.Superelliptic.Branches.Polygon.Directions
import Purelib.Curves.Superelliptic.Branches.Polygon.Winding
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation
import Purelib.Curves.Superelliptic.Branches.Holes.Separation
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rational.Box.Separation.Certificate
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.Polynomial.Winding.Polygon.Normalized
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open Purelib.Polynomial.Dense.Gaussian

/-! # Quartic double-cover polygon regressions -/

namespace TestPurelib.Curves.Superelliptic.Inputs

open Purelib.Curves
open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (BranchGrid Cap)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed (ChartDomains)

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations (Lift)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle (BranchOverlaps)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Topology.Chain
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon
open Purelib.Geometry
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg)

section

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric

/-- The double-cover packet constructs both complete closed polygon channels without supplied closing certificates. -/
private def quartic_double_hole_packet_parameter_polygon
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    (requested : Fraction.Rational) (positive : 0 < requested) :
    (path : overlaps.ParameterPath requested) × path.Polygon :=
  let path := BranchOverlaps.ParameterPath.ofOverlaps overlaps requested positive
  ⟨path, ParameterPath.Polygon.ofPath path⟩

/-- The double-cover cyclic comparison request reads its same stored original endpoint-comparison entry. -/
private def quartic_double_hole_packet_parameter_seam
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (index : Fin cycle.edges.length) :=
  path.seams.get index

/-- Independent later double-cover endpoint samples pay the same retained cyclic seam accuracy. -/
private theorem quartic_double_hole_packet_parameter_seam_samples
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (index : Fin cycle.edges.length)
    {leftStage rightStage : Nat} (leftLater : path.sampling.stage ≤ leftStage)
    (rightLater : path.sampling.stage ≤ rightStage) :
    Gaussian.Norm.Basic.normSq ((path.targets.overlap index).input.sample leftStage -
      (path.sources.overlap (overlaps.next index)).input.sample rightStage) < path.sampling.accuracy :=
  path.seam_samples index leftLater rightLater

/-- The actual double-cover parameter and affine polygon words close at their same original cached anchors. -/
private theorem quartic_double_hole_packet_parameter_polygon_closed
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon) :
    PathEndpoints Prod.fst Prod.snd polygon.parameterEdges
      (path.first.get polygon.firstIndex) (path.first.get polygon.firstIndex) ∧
    PathEndpoints Prod.fst Prod.snd polygon.affineEdges
      (path.first.affine polygon.firstIndex) (path.first.affine polygon.firstIndex) :=
  ⟨polygon.parameter_closed, polygon.affine_closed⟩

/-- The complete double-cover parameter polygon includes every original chord and connector at the retained count. -/
private theorem quartic_double_hole_packet_parameter_polygon_count
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon) :
    polygon.parameterEdges.length = cycle.edges.length * (2 ^ path.sampling.depth + 1) ∧
      polygon.affineEdges.length = cycle.edges.length * (2 ^ path.sampling.depth + 1) :=
  ⟨polygon.parameterEdges_length, polygon.affineEdges_length⟩

/-- Every complete double-cover polygon edge stays in its original outer cap and excludes the entire inner cap. -/
private theorem quartic_double_hole_packet_parameter_polygon_geometry
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon)
    {edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical} (member : List.Mem edge polygon.parameterEdges)
    (inner : overlaps.InnerCap) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    overlaps.parameters.lower / 4 ≤ Gaussian.Norm.Basic.normSq (Rational.Affine.line edge.1 (edge.2 - edge.1) time) ∧
      overlaps.cap.box.Contains (Rational.Affine.line edge.1 (edge.2 - edge.1) time) ∧
      ¬inner.val.box.Contains (Rational.Affine.line edge.1 (edge.2 - edge.1) time) :=
  ⟨polygon.parameter_lower member unit, polygon.parameter_inside member unit,
    polygon.parameter_outside_innerCap member inner unit⟩

/-- The double-cover client reads the joined parameter bank from its one retained original polygon construction. -/
private def quartic_double_hole_packet_joined_parameter_edges
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    (requested : Fraction.Rational) (positive : 0 < requested) :
    List (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) :=
  let built := quartic_double_hole_packet_parameter_polygon prepared realized hole original overlaps requested positive
  built.2.joinedParameterEdges

/-- Both joined double-cover channels close at the same original cached parameter and affine anchors. -/
private theorem quartic_double_hole_packet_joined_polygon_closed
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon) :
    PathEndpoints Prod.fst Prod.snd polygon.joinedParameterEdges
      (path.first.get polygon.firstIndex) (path.first.get polygon.firstIndex) ∧
    PathEndpoints Prod.fst Prod.snd polygon.joinedAffineEdges
      (path.first.affine polygon.firstIndex) (path.first.affine polygon.firstIndex) :=
  ⟨polygon.joined_parameter_closed, polygon.joined_affine_closed⟩

/-- The joined double-cover word retains every original bounded chord in order at the original dyadic count. -/
private theorem quartic_double_hole_packet_joined_polygon_inventory
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon) :
    polygon.joinedSegments =
      (List.ofFn fun row : Fin cycle.edges.length => row).flatMap
        (fun row => List.ofFn fun position : Fin path.chords.length => (row, some position)) ∧
      polygon.joinedParameterEdges.length = cycle.edges.length * 2 ^ path.sampling.depth ∧
      polygon.joinedAffineEdges.length = cycle.edges.length * 2 ^ path.sampling.depth :=
  ⟨polygon.joined_segments_chords, polygon.joinedParameterEdges_length, polygon.joinedAffineEdges_length⟩

/-- Every joined double-cover segment keeps the original positive floor, outer cap and entire inner-cap exclusion. -/
private theorem quartic_double_hole_packet_joined_polygon_geometry
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon)
    {edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical} (member : List.Mem edge polygon.joinedParameterEdges)
    (inner : overlaps.InnerCap) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    overlaps.parameters.lower / 4 ≤ Gaussian.Norm.Basic.normSq (Rational.Affine.line edge.1 (edge.2 - edge.1) time) ∧
      overlaps.cap.box.Contains (Rational.Affine.line edge.1 (edge.2 - edge.1) time) ∧
      ¬inner.val.box.Contains (Rational.Affine.line edge.1 (edge.2 - edge.1) time) :=
  ⟨polygon.joined_parameter_lower member unit, polygon.joined_parameter_inside member unit,
    polygon.joined_parameter_outside_innerCap member inner unit⟩

/-- Every synchronized joined double-cover affine segment stays on its same original hole perimeter. -/
private theorem quartic_double_hole_packet_joined_affine_boundary
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon)
    {edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical} (member : List.Mem edge polygon.joinedAffineEdges)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Rational.Box.Boundary.OnBoxBoundary (prepared.faces.holes[hole.val]'hole.isLt).cell.box
      (Rational.Affine.line edge.1 (edge.2 - edge.1) time) :=
  polygon.joined_affine_onBoundary member unit

/-- The double-cover client produces one actual direction-prepared path and joined polygon. -/
private def quartic_double_hole_packet_prepared_joined_polygon
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested) :
    (retained : {value : overlaps.ParameterPath requested //
      value = sampling.prepareDirections.refineSeams.path}) × retained.val.Polygon :=
  ParameterPath.Polygon.ofPreparation sampling.prepareDirections

/-- The double-cover normalization consumes the same actual prepared path and polygon values. -/
private def quartic_double_hole_packet_prepared_joined_normalization
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested) :=
  let built := quartic_double_hole_packet_prepared_joined_polygon prepared realized hole original overlaps sampling
  built.2.joinedNormalize

/-- The double-cover client computes its finite interior request from the actual retained point program. -/
private def quartic_double_hole_packet_sheet_interior_request
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {stage : Nat} (point : overlaps.ParameterPoint stage) (index : Fin cycle.edges.length) :=
  point.interiorRequest index

/-- A paid double-cover sample keeps nearby readings inside its same original sheet source box. -/
private theorem quartic_double_hole_packet_sheet_interior_geometry
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {stage : Nat} (point : overlaps.ParameterPoint stage) (index : Fin cycle.edges.length)
    (request : Exteriors.Occurrence.Samples.InteriorRequest (point.readings.samples index))
    (later : request.stage ≤ stage) {other : Gaussian.Basic.Canonical}
    (near : Gaussian.Norm.Basic.normSq (other - point.get index) ≤ point.sheetClearance index) :
    0 < point.sheetClearance index ∧ (point.sheetBox index).Contains other :=
  ⟨point.sheetClearance_positive index, point.sheetBox_contains_of_near index request later near⟩

/-- Complete original double-cover chords with different retained sheets over one occurrence are disjoint. -/
private theorem quartic_double_hole_packet_sheet_chords_separated
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {stage otherStage : Nat} (first : overlaps.ParameterChord stage)
    (last : overlaps.ParameterChord otherStage) {firstIndex lastIndex : Fin cycle.edges.length}
    (position : (cycle.source firstIndex).position = (cycle.source lastIndex).position)
    (different : (cycle.source firstIndex).sheet ≠ (cycle.source lastIndex).sheet)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) : first.point firstIndex firstTime ≠ last.point lastIndex lastTime :=
  first.ne_of_sheet_labels last position different firstUnit lastUnit

/-- Every complete actual double-cover joined edge stays in its original incoming sheet source box. -/
private theorem quartic_double_hole_packet_joined_sheet_box
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon)
    {entry : BranchOverlaps.ParameterPath.Segment path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))}
    (member : List.Mem entry polygon.joinedReadings) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    (path.first.sheetBox entry.1.1).Contains
      (Rational.Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) time) :=
  polygon.joinedReadings_inside_sheetBox member unit

/-- Distinct original double-cover packet rows over one occurrence have disjoint complete joined edges. -/
private theorem quartic_double_hole_packet_joined_sheet_separation
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon)
    {first last : BranchOverlaps.ParameterPath.Segment path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))}
    (firstMember : List.Mem first polygon.joinedReadings) (lastMember : List.Mem last polygon.joinedReadings)
    (position : (cycle.source first.1.1).position = (cycle.source last.1.1).position)
    (different : first.1.1 ≠ last.1.1)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Rational.Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Rational.Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime :=
  polygon.joined_ne_of_same_occurrence firstMember lastMember position different firstUnit lastUnit

/-- The complete first double-cover joined chord stays in its actual predecessor's original sheet box. -/
private theorem quartic_double_hole_packet_joined_predecessor_box
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation) (path : overlaps.ParameterPath requested)
    (pathEq : path = directions.refineSeams.path) (polygon : path.Polygon)
    {entry : BranchOverlaps.ParameterPath.Segment path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))}
    (member : List.Mem entry polygon.joinedReadings) {position : Fin path.chords.length}
    (positionEq : entry.1.2 = some position) (initial : position.val = 0)
    (predecessor : Fin cycle.edges.length) (rowEq : entry.1.1 = overlaps.next predecessor)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    (path.last.sheetBox predecessor).Contains
      (Rational.Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) time) :=
  ParameterPath.Polygon.joinedReadings_first_inside_predecessor directions path pathEq polygon
    member positionEq initial predecessor rowEq unit

/-- A first double-cover outgoing joined chord avoids every nonmatching incoming sheet over its predecessor's base. -/
private theorem quartic_double_hole_packet_joined_predecessor_separation
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation) (path : overlaps.ParameterPath requested)
    (pathEq : path = directions.refineSeams.path) (polygon : path.Polygon)
    {first last : BranchOverlaps.ParameterPath.Segment path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))}
    (firstMember : List.Mem first polygon.joinedReadings) (lastMember : List.Mem last polygon.joinedReadings)
    {position : Fin path.chords.length} (positionEq : last.1.2 = some position) (initial : position.val = 0)
    (predecessor : Fin cycle.edges.length) (rowEq : last.1.1 = overlaps.next predecessor)
    (basePosition : (cycle.source first.1.1).position = (cycle.source predecessor).position)
    (different : first.1.1 ≠ predecessor)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Rational.Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Rational.Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime :=
  ParameterPath.Polygon.joined_ne_of_nonmatching_predecessor directions path pathEq polygon
    firstMember lastMember positionEq initial predecessor rowEq basePosition different firstUnit lastUnit

/-- One retained affine step separates complete double-cover joined edges from arbitrary rows. -/
private theorem quartic_double_hole_packet_joined_affine_gap_separation
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation) (path : overlaps.ParameterPath requested)
    (pathEq : path = directions.refineSeams.path) (polygon : path.Polygon)
    {first last : BranchOverlaps.ParameterPath.Segment path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))}
    (firstMember : List.Mem first polygon.joinedReadings) (lastMember : List.Mem last polygon.joinedReadings)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (firstGap : Gaussian.Norm.Basic.normSq (first.2.1.2 - first.2.2.2) ≤
      Gaussian.Norm.Basic.normSq
        (Rational.Affine.line first.2.1.2 (first.2.2.2 - first.2.1.2) firstTime -
          Rational.Affine.line last.2.1.2 (last.2.2.2 - last.2.1.2) lastTime)) :
    Rational.Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Rational.Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime :=
  ParameterPath.Polygon.joined_ne_of_affine_gap directions path pathEq polygon
    firstMember lastMember firstUnit lastUnit
    ((Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (directions.stepBound_le first.1.1)
      (quarterRadius_nonneg (by decide) path.sampling.depth)).trans
        ((polygon.joinedReadings_affine_displacement firstMember).symm.trans_le firstGap))

/-- A following original chord separates complete double-cover joined readings across their actual next base vertex. -/
private theorem quartic_double_hole_packet_joined_following_separation
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation) (path : overlaps.ParameterPath requested)
    (pathEq : path = directions.refineSeams.path) (polygon : path.Polygon)
    {first last : BranchOverlaps.ParameterPath.Segment path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))}
    (firstMember : List.Mem first polygon.joinedReadings) (lastMember : List.Mem last polygon.joinedReadings)
    (nextRow : last.1.1 = overlaps.next first.1.1)
    (position : Fin path.chords.length) (selected : first.1.2 = some position)
    (intervening : BranchOverlaps.ParameterChord overlaps path.sampling.stage)
    (before between after : List (BranchOverlaps.ParameterChord overlaps path.sampling.stage))
    (word : path.chords = List.append before ((List.get path.chords position) ::
      (List.append between (intervening :: after))))
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Rational.Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Rational.Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime := by
  have labelRead :
      (original.boundary.occurrence (cycle.source last.1.1).position).key.1 =
        (original.boundary.occurrence (cycle.source (overlaps.next first.1.1)).position).key.1 :=
    congrArg
      (fun row : Fin cycle.edges.length => (original.boundary.occurrence (cycle.source row).position).key.1)
      nextRow
  have baseJoin :
      (original.boundary.occurrence (cycle.source first.1.1).position).key.2 =
        (original.boundary.occurrence (cycle.source last.1.1).position).key.1 :=
    (overlaps.adjacent_key first.1.1).trans labelRead.symm
  exact ParameterPath.Polygon.joined_ne_of_following_chord
    (domains := quartic_double_branch_domains) (cells := prepared.cells) (refined := prepared.refined)
    (vertices := realized.vertices) (identified := realized.identified) (boundary := original.boundary)
    (cycle := cycle) (overlaps := overlaps) (originalSampling := sampling)
    directions path pathEq polygon firstMember lastMember baseJoin position selected intervening
    before between after word firstUnit lastUnit

/-- A preceding original chord separates complete double-cover joined readings across their actual next base vertex. -/
private theorem quartic_double_hole_packet_joined_preceding_separation
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation) (path : overlaps.ParameterPath requested)
    (pathEq : path = directions.refineSeams.path) (polygon : path.Polygon)
    {first last : BranchOverlaps.ParameterPath.Segment path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))}
    (firstMember : List.Mem first polygon.joinedReadings) (lastMember : List.Mem last polygon.joinedReadings)
    (nextRow : last.1.1 = overlaps.next first.1.1)
    (position : Fin path.chords.length) (selected : last.1.2 = some position)
    (intervening : BranchOverlaps.ParameterChord overlaps path.sampling.stage)
    (before between after : List (BranchOverlaps.ParameterChord overlaps path.sampling.stage))
    (word : path.chords = List.append before (intervening ::
      (List.append between ((List.get path.chords position) :: after))))
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Rational.Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Rational.Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime := by
  have labelRead :
      (original.boundary.occurrence (cycle.source last.1.1).position).key.1 =
        (original.boundary.occurrence (cycle.source (overlaps.next first.1.1)).position).key.1 :=
    congrArg
      (fun row : Fin cycle.edges.length => (original.boundary.occurrence (cycle.source row).position).key.1)
      nextRow
  have baseJoin :
      (original.boundary.occurrence (cycle.source first.1.1).position).key.2 =
        (original.boundary.occurrence (cycle.source last.1.1).position).key.1 :=
    (overlaps.adjacent_key first.1.1).trans labelRead.symm
  exact ParameterPath.Polygon.joined_ne_of_preceding_chord
    (domains := quartic_double_branch_domains) (cells := prepared.cells) (refined := prepared.refined)
    (vertices := realized.vertices) (identified := realized.identified) (boundary := original.boundary)
    (cycle := cycle) (overlaps := overlaps) (originalSampling := sampling)
    directions path pathEq polygon firstMember lastMember baseJoin position selected intervening
    before between after word firstUnit lastUnit

/-- The complete actual double-cover joined segment has its own internally paid curve-equation residual. -/
private theorem quartic_double_hole_packet_joined_segment_residual
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation) (path : overlaps.ParameterPath requested)
    (pathEq : path = directions.refineSeams.path) (polygon : path.Polygon)
    {entry : BranchOverlaps.ParameterPath.Segment path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))}
    (member : List.Mem entry polygon.joinedReadings) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (quarticDoubleCurve.polynomial.eval (Rational.Affine.line entry.2.1.2 (entry.2.2.2 - entry.2.1.2) time) -
        (Rational.Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) time) ^ 2) ≤
      2 * overlaps.remainderBound entry.1.1 1 1 * (quarterRadius 1 path.sampling.depth) ^ 2 :=
  ParameterPath.Polygon.joinedReadings_residual directions path pathEq polygon member unit

/-- Nonneighbor actual double-cover joined intervals of the same original occurrence row are disjoint. -/
private theorem quartic_double_hole_packet_joined_nonadjacent_geometry
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation) (path : overlaps.ParameterPath requested)
    (pathEq : path = directions.refineSeams.path) (polygon : path.Polygon)
    {first last : BranchOverlaps.ParameterPath.Segment path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))}
    (firstMember : List.Mem first polygon.joinedReadings) (lastMember : List.Mem last polygon.joinedReadings)
    (sameRow : first.1.1 = last.1.1)
    (firstPosition lastPosition : Fin path.chords.length)
    (firstSelected : first.1.2 = some firstPosition) (lastSelected : last.1.2 = some lastPosition)
    (skipped : overlaps.ParameterChord path.sampling.stage)
    (before between after : List (overlaps.ParameterChord path.sampling.stage))
    (word : path.chords = List.append before ((List.get path.chords firstPosition) ::
      (List.append between (skipped :: (List.get path.chords lastPosition) :: after))))
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Rational.Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Rational.Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime := by
  exact ParameterPath.Polygon.joined_nonadjacent_point_ne
    (domains := quartic_double_branch_domains) (cells := prepared.cells) (refined := prepared.refined)
    (vertices := realized.vertices) (identified := realized.identified) (boundary := original.boundary)
    (cycle := cycle) (overlaps := overlaps) (originalSampling := sampling)
    directions path pathEq polygon firstMember lastMember sameRow
    firstPosition lastPosition firstSelected lastSelected skipped before between after word firstUnit lastUnit

/-- Every actual double-cover prepared joined edge is injective in its affine parameter. -/
private theorem quartic_double_hole_packet_joined_edge_injective
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation) (path : overlaps.ParameterPath requested)
    (pathEq : path = directions.refineSeams.path) (polygon : path.Polygon)
    {edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical} (member : List.Mem edge polygon.joinedParameterEdges) :
    Function.Injective (Rational.Affine.line edge.1 (edge.2 - edge.1)) :=
  ParameterPath.Polygon.joined_parameter_injective directions path pathEq polygon member

/-- Consecutive actual double-cover joined edges meet exactly at their shared endpoint. -/
private theorem quartic_double_hole_packet_joined_consecutive_geometry
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation) (path : overlaps.ParameterPath requested)
    (pathEq : path = directions.refineSeams.path) (polygon : path.Polygon)
    (first last : BranchOverlaps.ParameterPath.Segment path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)))
    (before after : List (BranchOverlaps.ParameterPath.Segment path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))))
    (word : polygon.joinedReadings = List.append before (first :: last :: after))
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Rational.Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime =
      Rational.Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime ↔ firstTime = 1 ∧ lastTime = 0 :=
  ParameterPath.Polygon.joined_consecutive_point_eq_iff directions path pathEq polygon
    first last before after word firstUnit lastUnit

/-- The final and first actual double-cover joined edges meet exactly at the retained closed anchor. -/
private theorem quartic_double_hole_packet_joined_cyclic_geometry
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation) (path : overlaps.ParameterPath requested)
    (pathEq : path = directions.refineSeams.path) (polygon : path.Polygon)
    (first last : BranchOverlaps.ParameterPath.Segment path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)))
    (middle : List (BranchOverlaps.ParameterPath.Segment path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))))
    (word : polygon.joinedReadings = last :: (List.append middle [first]))
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Rational.Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime =
      Rational.Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime ↔ firstTime = 1 ∧ lastTime = 0 :=
  ParameterPath.Polygon.joined_cyclic_point_eq_iff directions path pathEq polygon
    first last middle word firstUnit lastUnit

/-- The double-cover client computes joined normalization from its one original retained polygon construction. -/
private def quartic_double_hole_packet_joined_polygon_normalization
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    (requested : Fraction.Rational) (positive : 0 < requested) :=
  let built := quartic_double_hole_packet_parameter_polygon prepared realized hole original overlaps requested positive
  built.2.joinedNormalize

/-- The actual double-cover joined word retains raw coordinate winding minus four without a supplied comparison. -/
private theorem quartic_double_hole_packet_joined_polygon_winding
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon) :
    Winding.Polygon.Basic.closedRaw Monomial.Coordinate.coordinatePolynomial
      (path.first.get polygon.firstIndex) polygon.joinedParameterVertices = -4 :=
  polygon.joined_parameter_winding

/-- The double-cover joined word's own finite phase computes normalized inward winding minus one. -/
private theorem quartic_double_hole_packet_joined_polygon_normalized_winding
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon) :
    polygon.joinedNormalize.winding = -1 := polygon.joined_normalized_winding

/-- The double-cover polygon computes its own finite phase and normalized winding without supplied certificates. -/
private def quartic_double_hole_packet_parameter_polygon_normalization
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon) :=
  polygon.normalize

/-- Every displayed positive power scales the same original double-cover parameter polygon's raw winding. -/
private theorem quartic_double_hole_packet_parameter_polygon_power
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon)
    (exponent : Nat) :
    Winding.Polygon.Basic.closedRaw (Dense.Gaussian.Power.Coordinate.coordinatePositivePower exponent)
      (path.first.get polygon.firstIndex) polygon.parameterVertices =
        ((exponent + 1 : Nat) : Int) *
          Winding.Polygon.Basic.closedRaw Monomial.Coordinate.coordinatePolynomial
            (path.first.get polygon.firstIndex) polygon.parameterVertices := polygon.power_winding exponent

/-- The original double-cover affine polygon preserves the same retained packet's polynomial winding sum. -/
private theorem quartic_double_hole_packet_parameter_polygon_affine_winding
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon) :
    Winding.Polygon.Basic.closedRaw quarticDoubleCurve.polynomial (path.first.affine polygon.firstIndex)
      polygon.affineVertices =
        (cycle.edges.map fun edge : Stokes.OrientedEdge realized.vertices.count =>
          (Dense.Gaussian.Path.Segment.segment quarticDoubleCurve.polynomial (realized.vertices.coordinate edge.start)
            (realized.vertices.coordinate edge.finish)).doubledWinding).sum := polygon.affine_winding_eq_packet

/-- The original double-cover packet's same cached affine polygon has polynomial winding minus eight internally. -/
private theorem quartic_double_hole_packet_parameter_polygon_affine_winding_value
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon) :
    Winding.Polygon.Basic.closedRaw quarticDoubleCurve.polynomial (path.first.affine polygon.firstIndex)
      polygon.affineVertices = -8 := polygon.affine_winding

/-- The original double cover reads the same retained power polynomial and its paid cap comparison budget. -/
private theorem quartic_double_hole_packet_parameter_polygon_power_cache
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon) :
    path.sampling.powerPolynomial.eval (path.first.get polygon.firstIndex) =
        path.first.get polygon.firstIndex ^ 2 ∧
      (1 : Fraction.Rational) ≤ path.sampling.lipschitz ∧
      (64 * path.sampling.lipschitz) * path.sampling.accuracy ≤ overlaps.parameters.clearance.bound :=
  ⟨path.sampling.powerPolynomial_eval _, path.sampling.one_le_lipschitz, path.sampling.power_paid⟩

/-- The original double cover constructs the full powered comparison on its same retained paired polygon words. -/
private theorem quartic_double_hole_packet_parameter_polygon_homotopy
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon) :
    Winding.Polygon.Comparison.ClosedHomotopyFormula quarticDoubleCurve.polynomial
      (Dense.Gaussian.Power.Coordinate.coordinatePositivePower 1)
      (path.first.affine polygon.firstIndex) polygon.affineVertices
      (path.first.get polygon.firstIndex) polygon.parameterVertices := polygon.homotopy

/-- The original double-cover edge computes a separating request and resamples both endpoint caches.

The original affine readings and complete inverse banks are retained, and
the constructed request proves parameter apartness without extra geometry.
-/
private def quartic_double_hole_packet_separated_endpoints
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (index : Fin cycle.edges.length) :
    (request : BranchOverlaps.ParameterPoint.SeparationRequest path.sampling path.first path.last index index) ×
      {points : overlaps.ParameterPoint request.2.stage × overlaps.ParameterPoint request.2.stage //
        points.1.get index ≠ points.2.get index ∧
        (∀ position, points.1.affine position = path.first.affine position ∧
          points.2.affine position = path.last.affine position) ∧
        HEq points.1.readings path.first.readings ∧ HEq points.2.readings path.last.readings} := by
  let request := BranchOverlaps.ParameterPath.endpointSeparation overlaps path index
  let first := path.first.resample request.2.stage
  let last := path.last.resample request.2.stage
  refine ⟨request, ⟨(first, last), ?_⟩⟩
  exact ⟨BranchOverlaps.ParameterPath.endpointSeparation_ne overlaps path index,
    (fun position => ⟨path.first.resample_affine _ position, path.last.resample_affine _ position⟩),
    path.first.resample_readings _, path.last.resample_readings _⟩

/-- The original double-cover packet's actual inward parameter polygon has raw winding minus four. -/
private theorem quartic_double_hole_packet_parameter_polygon_parameter_winding
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon) :
    Winding.Polygon.Basic.closedRaw Monomial.Coordinate.coordinatePolynomial
      (path.first.get polygon.firstIndex) polygon.parameterVertices = -4 := polygon.parameter_winding

/-- The original double-cover packet computes its complete affine pair bank and paid whole-segment sampling budget. -/
private def quartic_double_hole_packet_parameter_separation
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    (requested : Fraction.Rational) (positive : 0 < requested) :
    BranchOverlaps.ParameterPath.Separation overlaps requested :=
  BranchOverlaps.ParameterPath.Separation.ofOverlaps original.boundary overlaps requested positive

/-- Every successful stored double-cover affine check separates the corresponding whole parameter segments. -/
private theorem quartic_double_hole_packet_parameter_separation_segments
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (separated : BranchOverlaps.ParameterPath.Separation overlaps requested)
    (first last : BranchOverlaps.ParameterPath.Segment separated.path)
    {certificate : Rational.Box.SeparationCertificate (separated.bank.box (cycle.source first.1).position)
      (separated.bank.box (cycle.source last.1).position)}
    (found : separated.bank.pair (cycle.source first.1).position (cycle.source last.1).position = some certificate)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) : first.point firstTime ≠ last.point lastTime :=
  separated.segments_ne first last found firstUnit lastUnit

/-- A successful stored double-cover affine check separates the same prepared polygon's complete joined edges. -/
private theorem quartic_double_hole_packet_separated_joined_segments
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (separated : BranchOverlaps.ParameterPath.Separation overlaps requested)
    (polygon : separated.path.Polygon)
    {first last : BranchOverlaps.ParameterPath.Segment separated.path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))}
    (firstMember : List.Mem first polygon.joinedReadings) (lastMember : List.Mem last polygon.joinedReadings)
    {certificate : Rational.Box.SeparationCertificate (separated.bank.box (cycle.source first.1.1).position)
      (separated.bank.box (cycle.source last.1.1).position)}
    (found : separated.bank.pair (cycle.source first.1.1).position
      (cycle.source last.1.1).position = some certificate)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Rational.Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Rational.Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime :=
  separated.joined_segments_ne polygon firstMember lastMember found firstUnit lastUnit

/-- The same double-cover affine separation preparation supplies its own joined-edge injectivity. -/
private theorem quartic_double_hole_packet_separated_joined_injective
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (separated : BranchOverlaps.ParameterPath.Separation overlaps requested)
    (polygon : separated.path.Polygon)
    {edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical} (member : List.Mem edge polygon.joinedParameterEdges) :
    Function.Injective (Rational.Affine.line edge.1 (edge.2 - edge.1)) :=
  ParameterPath.Polygon.joined_parameter_injective
    separated.directions separated.path separated.path_eq polygon member

/-- The same double-cover separation preparation certifies the actual joined polygon's final-to-first meeting. -/
private theorem quartic_double_hole_packet_separated_joined_cyclic
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (separated : BranchOverlaps.ParameterPath.Separation overlaps requested)
    (polygon : separated.path.Polygon)
    (first last : BranchOverlaps.ParameterPath.Segment separated.path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)))
    (middle : List (BranchOverlaps.ParameterPath.Segment separated.path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))))
    (word : polygon.joinedReadings = last :: (List.append middle [first]))
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Rational.Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime =
      Rational.Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime ↔ firstTime = 1 ∧ lastTime = 0 :=
  ParameterPath.Polygon.joined_cyclic_point_eq_iff
    separated.directions separated.path separated.path_eq polygon first last middle word firstUnit lastUnit

/-- An absent double-cover pair check proves that its original hulls lack a strict coordinate gap. -/
private theorem quartic_double_hole_packet_parameter_separation_absent
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (separated : BranchOverlaps.ParameterPath.Separation overlaps requested)
    (first last : Fin original.boundary.keys.length) (absent : separated.bank.pair first last = none) :
    ¬(separated.bank.box first).Separated (separated.bank.box last) := separated.bank.pair_none first last absent

/-- An absent double-cover affine check classifies the actual original rows or their retained affine endpoint join. -/
private theorem quartic_double_hole_packet_parameter_separation_classification
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (separated : BranchOverlaps.ParameterPath.Separation overlaps requested)
    (first last : Fin cycle.edges.length)
    (absent : separated.bank.pair (cycle.source first).position (cycle.source last).position = none) :
    (cycle.source first).position = (cycle.source last).position ∨
      separated.path.last.affine first = separated.path.first.affine last ∨
        separated.path.last.affine last = separated.path.first.affine first :=
  separated.rows_of_pair_none first last absent

/-- Intersecting actual double-cover joined segments belong to the same retained row or its cyclic neighbors. -/
private theorem quartic_double_hole_packet_joined_intersection_rows
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (separated : BranchOverlaps.ParameterPath.Separation overlaps requested)
    (polygon : separated.path.Polygon)
    {first last : BranchOverlaps.ParameterPath.Segment separated.path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))}
    (firstMember : List.Mem first polygon.joinedReadings) (lastMember : List.Mem last polygon.joinedReadings)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (same : Rational.Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime =
      Rational.Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime) :
    first.1.1 = last.1.1 ∨ last.1.1 = overlaps.next first.1.1 ∨ first.1.1 = overlaps.next last.1.1 :=
  separated.joined_rows_of_point_eq polygon firstMember lastMember firstUnit lastUnit same

/-- A double-cover joined intersection across an original base join uses the retained final and initial chords. -/
private theorem quartic_double_hole_packet_joined_intersection_positions
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (separated : BranchOverlaps.ParameterPath.Separation overlaps requested)
    (polygon : separated.path.Polygon)
    {first last : BranchOverlaps.ParameterPath.Segment separated.path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))}
    (firstMember : List.Mem first polygon.joinedReadings) (lastMember : List.Mem last polygon.joinedReadings)
    (baseJoin : (original.boundary.occurrence (cycle.source first.1.1).position).key.2 =
      (original.boundary.occurrence (cycle.source last.1.1).position).key.1)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (same : Rational.Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime =
      Rational.Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime) :
    ∃ firstPosition lastPosition : Fin separated.path.chords.length,
      first.1.2 = some firstPosition ∧ last.1.2 = some lastPosition ∧
        firstPosition.val + 1 = separated.path.chords.length ∧ lastPosition.val = 0 :=
  polygon.joined_join_positions_of_point_eq separated.directions separated.path separated.path_eq
    firstMember lastMember baseJoin firstUnit lastUnit same

/-- The actual double-cover joined polygon has exactly the original same-edge and directed-endpoint intersections. -/
private theorem quartic_double_hole_packet_joined_intersection_iff
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (separated : BranchOverlaps.ParameterPath.Separation overlaps requested)
    (polygon : separated.path.Polygon)
    {first last : BranchOverlaps.ParameterPath.Segment separated.path ×
      ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
        (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))}
    (firstMember : List.Mem first polygon.joinedReadings) (lastMember : List.Mem last polygon.joinedReadings)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Rational.Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime =
        Rational.Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime ↔
      (first.1 = last.1 ∧ firstTime = lastTime) ∨
        (first.1.Consecutive last.1 ∧ firstTime = 1 ∧ lastTime = 0) ∨
          (last.1.Consecutive first.1 ∧ firstTime = 0 ∧ lastTime = 1) :=
  separated.joined_point_eq_iff polygon firstMember lastMember firstUnit lastUnit

/-- Construct the original double-cover cached polygon together with its complete computed embeddedness proof. -/
private def quartic_double_hole_packet_embedded_polygon
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (separated : BranchOverlaps.ParameterPath.Separation overlaps requested)
    : {polygon : separated.path.Polygon // polygon.Embedded} :=
  ParameterPath.Polygon.ofSeparation separated

/-- Compute the complete bounded corner-direction bank on the actual retained double-cover polygon. -/
private def quartic_double_hole_packet_corner_directions
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (separated : BranchOverlaps.ParameterPath.Separation overlaps requested)
    (polygon : separated.path.Polygon) : polygon.CornerDirections :=
  polygon.cornerDirections separated

/-- The original double-cover polygon consumes the same whole-segment separation preparation. -/
private def quartic_double_hole_packet_separated_polygon
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    (requested : Fraction.Rational) (positive : 0 < requested) :
    (separated : BranchOverlaps.ParameterPath.Separation overlaps requested) × separated.path.Polygon :=
  let separated := BranchOverlaps.ParameterPath.Separation.ofOverlaps original.boundary overlaps requested positive
  ⟨separated, ParameterPath.Polygon.ofPath separated.path⟩

/-- The original double cover's same actual normalization computes integer winding minus one. -/
private theorem quartic_double_hole_packet_parameter_polygon_normalized_winding
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) (polygon : path.Polygon) :
    polygon.normalize.winding = -1 := polygon.normalized_winding

end

end TestPurelib.Curves.Superelliptic.Inputs
