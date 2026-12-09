module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Sewing
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Geometry
public import Purelib.Curves.Superelliptic.Branches.CollarFilling
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Queries
import Purelib.Topology.Surface.Cut.BoundaryPairs
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Data.List.Reverse
import Purelib.Geometry.Rational.Triangulation.Edges
import Purelib.Topology.Mesh.EdgeCancellation.Boundary
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Surface.Cut.VertexGluing
import Purelib.Topology.Surface.Cut.BoundaryVertices
import Purelib.Tactic.QuotientFreeOmega

/-!
# Pairing the retained closed collar filling

The original sewn cut boundary is paired by its original surface labels.
Its residual projected occurrences are exactly the retained outer boundary,
and its stored pairs have the original collar's vertex count.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Cut.VertexGluing (PairVertexJoin)
open Purelib.Topology.Surface.Cut.BoundaryPairs.SewingForest.SinglePolygon
  (edgePairing originalEdges_unique boundary_iff)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open Framed (ChartDomains)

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

namespace ParameterPath.Polygon.Collar.InnerFilling

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start} {path : ParameterPath overlaps requested}

/-- The closed mesh retains one original outer occurrence per original collar vertex.

The equality of the supplied mesh with its retained closure reads the same
cached outer word. That word's exact reversed indexed table supplies its
length without reducing the mesh constructor or scanning its boundary.
-/
theorem closeBoundary_boundary_length (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values)
    (closed : Stokes.Triangulation (2 * polygon.joinedReadings.length)
      (2 * collar.count + (collar.count - 3 + 1)))
    (closed_eq : closed = closeBoundary polygon collar values word_eq filled) :
    closed.boundary.length = collar.count := by
  have reading : closed.boundary = (closeBoundary polygon collar values word_eq filled).boundary :=
    congrArg (fun mesh => mesh.boundary) closed_eq
  have boundaryRead : closed.boundary = outerBoundary polygon collar :=
    reading.trans (closeBoundary_boundary polygon collar values word_eq filled)
  have length := congrArg List.length boundaryRead
  rewrite [outerBoundary_eq, Reverse.length_reverse, OfFn.Basic.length_ofFn] at length
  exact length.trans collar.count_eq.symm

/-- Exact cut and residual counts determine the number of retained pairs. -/
private theorem pairs_count (count pairs cut residual : Nat) (large : 3 ≤ count)
    (cutCount : cut = 2 * count + (count - 3 + 1) + 2) (residualCount : residual = count)
    (incidence : cut = residual + 2 * pairs) : pairs = count := by
  omega0

/-- Pair the same sewn cut boundary and retain its exact original physical boundary.

Positive original faces and exact contacts give unique nonloop directed
incidence. The original reduced outer word then identifies every residual
projected occurrence. Exact cut and physical-boundary counts determine
the retained pair count, without changing any cut vertex or sewn patch.
The supplied original vertex-star routes also identify exactly the cut
boundary vertices joined by those same stored pairs.
-/
def pairCut (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (inner : InnerCap overlaps)
    (outside : OutsideInnerCap polygon collar inner) (winding : InnerWordWinding polygon collar)
    (separated : NonneighborDisjoint polygon collar)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values)
    (closed : Stokes.Triangulation (2 * polygon.joinedReadings.length)
      (2 * collar.count + (collar.count - 3 + 1)))
    (closed_eq : closed = closeBoundary polygon collar values word_eq filled)
    (sewn : (forest : SewingForest closed.faces) × SinglePolygon forest)
    (connected : CornerWalks.VertexConnection closed.faces) :
    {pairing : ProjectedEdgePairing sewn.2.patch.cut.vertexLabels sewn.2.patch.cut.boundary //
      Stokes.EdgeReordering (pairing.boundary.map
        (VertexSewing.OrientedEdge.map sewn.2.patch.cut.vertexLabels)) closed.boundary ∧
      pairing.pairs.length = collar.count ∧
      ∀ first last : Fin sewn.2.patch.cut.count,
        first ∈ sewn.2.patch.cut.boundary.map Stokes.OrientedEdge.start →
        last ∈ sewn.2.patch.cut.boundary.map Stokes.OrientedEdge.start →
        (PairVertexJoin pairing.pairs first last ↔
          sewn.2.patch.cut.vertexLabels first = sewn.2.patch.cut.vertexLabels last)} := by
  let coordinates := vertex polygon collar
  have positive := closeBoundary_positive polygon collar values word_eq filled closed closed_eq
  have originalContacts := closeBoundary_intersections polygon collar clearance prepared inner outside winding
    separated values word_eq filled
  have contacts : Rational.Triangulation.FaceIntersections coordinates closed :=
    Eq.mpr (congrArg (fun mesh : Stokes.Triangulation (2 * polygon.joinedReadings.length)
      (2 * collar.count + (collar.count - 3 + 1)) =>
        Rational.Triangulation.FaceIntersections coordinates mesh) closed_eq) originalContacts
  have unique := Rational.Triangulation.edgeOccurrences_nodup coordinates closed positive contacts
  have nonloop (edge : Stokes.OrientedEdge (2 * polygon.joinedReadings.length))
      (member : edge ∈ Stokes.triangleEdgeOccurrences closed.faces) : edge.start ≠ edge.finish := by
    obtain ⟨face, side, same⟩ := (Stokes.triangleEdgeOccurrences_mem_iff closed.faces edge).mp member
    have boundaryMember := (Stokes.OrientedTriangle.boundary_mem_iff (closed.faces face) edge).mpr
      ⟨side, same⟩
    have different := Rational.Triangulation.boundary_edge_coordinates_ne coordinates (closed.faces face)
      (positive face) edge boundaryMember
    exact fun equal => different (congrArg coordinates equal)
  have originalBoundary : closed.boundary = (closeBoundary polygon collar values word_eq filled).boundary :=
    congrArg (fun mesh => mesh.boundary) closed_eq
  have boundaryRead : closed.boundary = outerBoundary polygon collar :=
    originalBoundary.trans (closeBoundary_boundary polygon collar values word_eq filled)
  have reduced : closed.boundary.Pairwise (fun first last => first ≠ last.reverse) :=
    Eq.mpr (congrArg (fun word : List (Stokes.OrientedEdge (2 * polygon.joinedReadings.length)) =>
      word.Pairwise (fun first last => first ≠ last.reverse)) boundaryRead) (outerBoundary_reduced polygon collar)
  let pairing := edgePairing sewn.2 nonloop
  have cutUnique : (sewn.2.patch.cut.boundary.map
      (VertexSewing.OrientedEdge.map sewn.2.patch.cut.vertexLabels)).Nodup := by
    rewrite [sewn.2.patch.cut.boundary_eq]
    exact BoundaryPairs.SewnPatch.boundary_unique sewn.2.patch (originalEdges_unique sewn.2 unique)
  have residualUnique := pairing.boundary_nodup cutUnique
  have physicalUnique := (Permutation.nodup_append_parts (closed.incidence.nodup unique)).1
  have ordering : Stokes.EdgeReordering (pairing.boundary.map
      (VertexSewing.OrientedEdge.map sewn.2.patch.cut.vertexLabels)) closed.boundary :=
    Stokes.EdgeReordering.ofPerm (Permutation.of_nodup_mem_iff residualUnique physicalUnique
      (fun edge => (boundary_iff sewn.2 unique pairing edge).trans
        (closed.boundary_mem_iff unique nonloop reduced edge).symm))
  have residualCount := ordering.length_eq
  rewrite [Map.length_map] at residualCount
  have physicalCount := closeBoundary_boundary_length polygon collar values word_eq filled closed closed_eq
  have large : 3 ≤ collar.count :=
    (Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm
  have counted : pairing.pairs.length = collar.count :=
    pairs_count collar.count pairing.pairs.length sewn.2.patch.cut.boundary.length pairing.boundary.length
      large sewn.2.boundaryCount (residualCount.trans physicalCount) pairing.length_eq
  have fibres (first last : Fin sewn.2.patch.cut.count)
      (firstMember : first ∈ sewn.2.patch.cut.boundary.map Stokes.OrientedEdge.start)
      (lastMember : last ∈ sewn.2.patch.cut.boundary.map Stokes.OrientedEdge.start) :
      PairVertexJoin pairing.pairs first last ↔
        sewn.2.patch.cut.vertexLabels first = sewn.2.patch.cut.vertexLabels last :=
    VertexGluing.SewingForest.SinglePolygon.vertexJoin_iff sewn.2 unique nonloop connected pairing
      ((BoundaryVertices.CutPatch.Assembly.active_iff_boundary sewn.2.patch.assembly first).mpr firstMember)
      ((BoundaryVertices.CutPatch.Assembly.active_iff_boundary sewn.2.patch.assembly last).mpr lastMember)
  exact ⟨pairing, ordering, counted, fibres⟩

end ParameterPath.Polygon.Collar.InnerFilling

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
