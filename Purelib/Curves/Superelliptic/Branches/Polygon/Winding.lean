module

public import Purelib.Curves.Superelliptic.Branches.Polygon
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Winding.Polygon.Subdivision
import Purelib.Polynomial.Winding.Polygon.Stationary
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.List.Fold
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Int.Arithmetic
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Superelliptic.Branches.Holes.Winding

open Purelib.Polynomial.Dense.Gaussian

/-!
# Polynomial winding of the retained affine hole polygon

Every original packet edge retains its own exact affine parameterization.
Finite Cauchy-index additivity collapses its sampled chord word to that
same edge. Cyclic connectors are stationary at the original shared affine
vertex, so the cached polygon preserves the complete packet's polynomial
winding without another continuation or a supplied comparison certificate.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Polygon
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

namespace ParameterPath

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

/-- The same cached affine chords preserve their original indexed packet edge's full polynomial winding.

Every retained scalar is the exact affine reading at its original dyadic
parameter. The same endpoint path telescopes the corresponding polynomial
restrictions from zero to one, retaining all chord occurrences.
-/
theorem affine_chords_winding (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length) :
    Winding.Polygon.Basic.chainRaw curve.polynomial (path.first.affine index)
      (path.chords.map fun chord => chord.2.affine index) =
        (Path.Segment.segment curve.polynomial
          (vertices.coordinate (cycle.edges[index.val]'index.isLt).start)
          (vertices.coordinate (cycle.edges[index.val]'index.isLt).finish)).doubledWinding := by
  let origin := vertices.coordinate (cycle.edges[index.val]'index.isLt).start
  let direction := vertices.coordinate (cycle.edges[index.val]'index.isLt).finish - origin
  have winding := Winding.Polygon.Subdivision.chainRaw_eq_of_path curve.polynomial origin direction
    path.endpoints (fun point => point.endpoint.parameter)
    (fun chord _member => (chord.1.affine_eq_line index) ▸ chord.1.affine_nonzero index)
  have readings : (path.chords.map fun chord =>
      Affine.line origin direction chord.2.endpoint.parameter) =
        path.chords.map (fun chord => chord.2.affine index) :=
    List.Map.map_congr_left (fun chord _member => (chord.2.affine_eq_line index).symm)
  rewrite [← path.first.affine_eq_line index, readings, path.first_time, path.last_time] at winding
  exact winding

/-- A complete original packet row has its unsplit edge's winding; its exact cyclic base connector contributes zero. -/
theorem affine_row_winding (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length) :
    ((path.row index).map fun segment =>
      (Path.Segment.segment curve.polynomial segment.affineEdge.1
        segment.affineEdge.2).doubledWinding).sum =
          (Path.Segment.segment curve.polynomial
            (vertices.coordinate (cycle.edges[index.val]'index.isLt).start)
            (vertices.coordinate (cycle.edges[index.val]'index.isLt).finish)).doubledWinding := by
  have chords := (Winding.Polygon.Basic.chainRaw_eq_pathSum curve.polynomial path.endpoints
    (fun point => point.affine index)).symm.trans (path.affine_chords_winding index)
  have readings := congrArg (fun word : List (Canonical × Canonical) =>
    (word.map fun edge => (Path.Segment.segment curve.polynomial edge.1 edge.2).doubledWinding).sum)
      (path.row_read index (fun point position => point.affine position))
  rewrite [List.Map.map_map, List.Map.map_append,
    List.Fold.sum_append Int.Arithmetic.zero_add Int.Arithmetic.add_assoc, List.Map.map_map] at readings
  change _ = (path.chords.map fun chord =>
    (Path.Segment.segment curve.polynomial (chord.1.affine index)
      (chord.2.affine index)).doubledWinding).sum +
        ((Path.Segment.segment curve.polynomial (path.last.affine index)
          (path.first.affine (overlaps.next index))).doubledWinding + 0) at readings
  rewrite [← path.seam_base index,
    Winding.Polygon.Stationary.segment_self_doubledWinding curve.polynomial _ (path.last.affine_nonzero index),
    Int.Arithmetic.zero_add, Int.add_zero] at readings
  exact readings.trans chords

/-- Concatenating the original bounded packet rows preserves their complete ordered unsplit winding sum. -/
private theorem affine_rows_winding (path : ParameterPath overlaps requested)
    (indices : List (Fin cycle.edges.length)) :
    ((indices.flatMap path.row).map fun segment =>
      (Path.Segment.segment curve.polynomial segment.affineEdge.1
        segment.affineEdge.2).doubledWinding).sum =
          (indices.map fun index =>
            (Path.Segment.segment curve.polynomial
              (vertices.coordinate (cycle.edges[index.val]'index.isLt).start)
              (vertices.coordinate (cycle.edges[index.val]'index.isLt).finish)).doubledWinding).sum := by
  induction indices with
  | nil => rfl
  | cons index remaining previous =>
      rewrite [List.Flatten.flatMap_cons, List.Map.map_append,
        List.Fold.sum_append Int.Arithmetic.zero_add Int.Arithmetic.add_assoc, path.affine_row_winding index,
        previous]
      rfl

namespace Polygon

variable {path : ParameterPath overlaps requested}

/-- The actual cached affine polygon has the polynomial winding of its same original complete indexed hole packet.

The polygon's own endpoint certificate removes its stationary closure.
Every original row then contributes exactly its unsplit source edge, with
the complete original packet order and multiplicity preserved.
-/
theorem affine_winding_eq_packet (polygon : Polygon path) :
    Winding.Polygon.Basic.closedRaw curve.polynomial (path.first.affine polygon.firstIndex)
      polygon.affineVertices =
        (cycle.edges.map fun edge =>
          (Path.Segment.segment curve.polynomial (vertices.coordinate edge.start)
            (vertices.coordinate edge.finish)).doubledWinding).sum := by
  have closing := Winding.Polygon.Stationary.closedRaw_eq_chainRaw curve.polynomial
    (path.first.affine polygon.firstIndex) polygon.affineVertices polygon.affine_terminal
      (path.first.affine_nonzero polygon.firstIndex)
  have retained := Winding.Polygon.Basic.chainRaw_eq_pathSum curve.polynomial polygon.affine_closed id
  change Winding.Polygon.Basic.chainRaw curve.polynomial (path.first.affine polygon.firstIndex)
    (polygon.affineEdges.map Prod.snd) = _ at retained
  rewrite [← polygon.affineVertices_eq, polygon.affineEdges_eq, List.Map.map_map, polygon.segments_eq] at retained
  have rows := path.affine_rows_winding (List.ofFn fun index : Fin cycle.edges.length => index)
  let value (edge : Stokes.OrientedEdge vertices.count) : Int :=
    (Path.Segment.segment curve.polynomial (vertices.coordinate edge.start)
      (vertices.coordinate edge.finish)).doubledWinding
  have indexed := List.OfFn.Basic.ofFn_map_cast cycle.edges rfl value
  rewrite [List.OfFn.Basic.map_ofFn] at rows
  exact closing.trans (retained.trans (rows.trans (congrArg List.sum indexed)))

/-- The same cached affine polygon has polynomial winding minus four times its original sheet count.

Its exact packet comparison preserves every retained occurrence. The
original inward hole packet supplies its own complete-cycle winding, so
the polygon needs no separately supplied winding or monodromy certificate.
-/
theorem affine_winding (polygon : Polygon path) :
    Winding.Polygon.Basic.closedRaw curve.polynomial (path.first.affine polygon.firstIndex)
      polygon.affineVertices = -4 * (sheets : Int) :=
  polygon.affine_winding_eq_packet.trans (cycle.winding)

end Polygon

end ParameterPath

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
