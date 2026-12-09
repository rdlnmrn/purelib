module

import TestPurelib.Curves.Superelliptic.Grid
import TestPurelib.Curves.Superelliptic.Holes
import Purelib.Curves.Superelliptic.Branches.Grid.Frame
import Purelib.Curves.Superelliptic.Branches.Punctures
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.Polygon
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve.Comparison
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve.Directions
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Basic
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Curves.Superelliptic.Branches.CollarFilling
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Geometry
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Sewing
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Vertices
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Cut
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Queries
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Seams
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Polygon.Ear.Filling
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Topology.Mesh.CornerWalks
import Purelib.Topology.Mesh.IndexedQuadrilaterals.Sewing
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Cut.PairedBoundary
import Purelib.Topology.Surface.Cut.Patch
import Purelib.Topology.Surface.Cut.VertexGluing
import Purelib.Topology.Surface.Word.ProjectedEdgePairs
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.SewingForest
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Superelliptic collars constructions and regression laws -/

namespace TestPurelib.Curves.Superelliptic.Inputs

open Purelib.Curves
open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (BranchGrid)

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations (Lift)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle (BranchOverlaps)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Topology.Mesh.CornerWalks (VertexConnection BoundaryLink)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Cut.VertexGluing (PairVertexJoin)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Mesh.IndexedQuadrilaterals (SingleCut)
open Purelib.Geometry
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid (PuncturedFaces)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed (ChartDomains)

section

open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon.Collar
  (SeamPreparation prepareSeam)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

section

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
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

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start} {path : BranchOverlaps.ParameterPath overlaps requested}

/-- Exact positive-side and arbitrary-query readings on the same retained collar word.

Both curve factories derive these statements from their original computed
collar, excluded cap and winding law. The proposition stores no numerical
data and leaves every executable query cache in its original owner.
-/
private def CollarQueryReadings (polygon : BranchOverlaps.ParameterPath.Polygon path)
    {directions : polygon.CornerDirections} (collar : polygon.Collar directions)
    (clearance : collar.InnerClearance polygon) (queries : collar.InnerQueries polygon clearance) : Prop :=
  let total (query : Gaussian.Basic.Canonical) : Int :=
    ((Stokes.VertexWord.boundary (queries.word polygon collar clearance)).map fun edge =>
      (Dense.Gaussian.Path.Segment.segment (Dense.Gaussian.Linear.Translated.translatedCoordinate query)
        (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum
  (∀ vertex, total (queries.right polygon collar clearance vertex) = 0 ∧
    total (queries.left polygon collar clearance vertex) = 4) ∧
  (∀ query, (∀ (edge : Fin (collar.count - 3 + 3)) (time : Fraction.Rational),
    (0 ≤ time ∧ time ≤ 1) → Rational.Polygon.Boundary.point (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (queries.word polygon collar clearance index)) edge time ≠ query) →
    total query = 0 ∨ total query = 4)

/-- The exact queries, inner filling, geometric closure, sewing and cut pairing of one collar construction.

The query word remains the index of the same original returned filling. Its closure
is retained with exact face contacts and the original outer boundary. The
combined sewing retains that same closed face bank and the original collar
patch. Its retained vertex-star routes identify exactly the cut vertices
joined by the same stored pairs, whose residual is the original outer word.
The original chord endpoint programs are materialized once at the saved
collar count, with their complete construction identity retained. One
computed request certifies their actual directions at all later stages.
-/
private def CollarInnerPacket (polygon : BranchOverlaps.ParameterPath.Polygon path)
    {directions : polygon.CornerDirections} (collar : polygon.Collar directions) :=
  (queries : {retained : (clearance : collar.InnerClearance polygon) ×
    collar.InnerQueries polygon clearance //
      CollarQueryReadings polygon collar retained.1 retained.2}) ×
    (filled : collar.InnerFilling polygon (queries.val.2.word polygon collar queries.val.1)) ×
      (closed : {closed : Stokes.Triangulation (2 * polygon.joinedReadings.length)
          (2 * collar.count + (collar.count - 3 + 1)) //
        closed = Collar.InnerFilling.closeBoundary polygon collar
          (queries.val.2.word polygon collar queries.val.1)
          (queries.val.2.word_eq polygon collar queries.val.1) filled ∧
        Rational.Triangulation.FaceIntersections (collar.vertex polygon) closed ∧
        closed.boundary = collar.outerBoundary polygon}) ×
      (completed : (forest : SewingForest closed.val.faces) × SinglePolygon forest) ×
      Collar.InnerFilling.PreparedVertices polygon collar
        (queries.val.2.word polygon collar queries.val.1) filled closed.val ×
      {paired : ProjectedEdgePairing completed.2.patch.cut.vertexLabels completed.2.patch.cut.boundary //
        Stokes.EdgeReordering (paired.boundary.map
          (VertexSewing.OrientedEdge.map completed.2.patch.cut.vertexLabels)) closed.val.boundary ∧
        paired.pairs.length = collar.count ∧
        ∀ first last : Fin completed.2.patch.cut.count,
          first ∈ completed.2.patch.cut.boundary.map Stokes.OrientedEdge.start →
          last ∈ completed.2.patch.cut.boundary.map Stokes.OrientedEdge.start →
          (PairVertexJoin paired.pairs first last ↔
            completed.2.patch.cut.vertexLabels first = completed.2.patch.cut.vertexLabels last)} ×
      (bank : {bank : BoundaryCurve.EndpointBank polygon //
        bank = BoundaryCurve.EndpointBank.ofPolygon polygon collar.count collar.count_eq}) ×
      {request : Search.Selection 1 path.sampling.stage ((quarterRadius 1 path.sampling.depth) ^ 2 / 2) //
        BoundaryCurve.EndpointBank.Forward polygon bank.val request}

/-- Compare the saved collar packet's original cyclic endpoint programs and their independent sample tails.

The supplied packet provides the same endpoint bank, count identity and
saved direction-request stage. The stored positive collar width pays the
finite input tolerance. Both channel comparisons and the actual original
Comparison are retained, without constructing another endpoint bank.
-/
private def collar_boundary_join (polygon : BranchOverlaps.ParameterPath.Polygon path)
    {directions : polygon.CornerDirections} (collar : polygon.Collar directions)
    (packet : CollarInnerPacket polygon collar) (embedded : polygon.Embedded)
    (index : Fin polygon.joinedReadings.length) :
    let bank := packet.2.2.2.2.2.2.1
    let request := packet.2.2.2.2.2.2.2.val
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
    BoundaryCurve.EndpointBank.SeamComparison polygon bank.val index next request.stage request.stage collar.width 1 :=
  let bank := packet.2.2.2.2.2.2.1
  let request := packet.2.2.2.2.2.2.2.val
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  BoundaryCurve.EndpointBank.compare_seam polygon bank.val collar.count collar.count_eq bank.property
    embedded index next rfl request.stage request.stage collar.width 1 collar.positive (by decide)

/-- The original retained collar, its geometric laws, sewing, seam query and inner-boundary caches.

This exact type view keeps the original dependent tuple and all of its
parents and indices. Both concrete curve families use the same interface.
-/
private def CollarConstruction (polygon : BranchOverlaps.ParameterPath.Polygon path)
    (ceiling : Fraction.Rational) (seam : Fin (2 * polygon.joinedReadings.length))
    (time : Fraction.Rational) :=
  (directions : polygon.CornerDirections) × (inner : overlaps.InnerCap) ×
      (collar : {collar : polygon.Collar directions // collar.width ≤ ceiling ∧
        (∀ index, 0 < collar.faceArea polygon index) ∧ collar.SeamSides polygon ∧
          collar.AdjacentIntersections polygon ∧ collar.DiagonalIntersections polygon ∧
            collar.OutsideInnerCap polygon inner ∧ collar.NonneighborDisjoint polygon ∧
              collar.ChartContains polygon ∧ collar.InnerEmbedded polygon ∧ collar.InnerWinding polygon ∧
                collar.Boundary polygon ∧ collar.SimpleBoundary polygon ∧ collar.FaceIntersections polygon ∧
                  Function.Injective (collar.vertex polygon) ∧
                    Rational.Polygon.Boundary.Embedded (Nat.zero_lt_succ (collar.count - 3 + 2))
                      (fun index => collar.inner (collar.innerWord polygon index)) ∧
                        collar.InnerWordWinding polygon}) ×
        VertexConnection collar.val.mesh.faces ×
        ((vertex : Fin (2 * polygon.joinedReadings.length)) → BoundaryLink collar.val.mesh vertex) ×
        (sewn : {sewn : (forest : SewingForest collar.val.mesh.faces) × SinglePolygon forest //
          sewn.2.patch.faceIndices.length = 2 * polygon.joinedReadings.length ∧
            sewn.2.patch.cut.boundary.length = 2 * polygon.joinedReadings.length + 2}) ×
        (cut : SingleCut collar.val.mesh sewn.val.2) ×
          (paths : PairedBoundary.Split cut.1 cut.2.val) ×
          {cycles : PairedBoundary.Cycles paths (Stokes.triangleEdgeOccurrences collar.val.mesh.faces) //
            collar.val.CycleOrder polygon cycles.before cycles.after} ×
          SeamPreparation overlaps polygon collar.val seam time ×
          CollarInnerPacket polygon collar.val

section InnerFillingReadings

open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Topology.Mesh

/-- Original mapped mesh and branch-point readings of one retained collar construction.

The same actual filling, query word and cap supply every face, edge and
jet. This proposition adds no numerical cache or preparation to either
curve factory; its bounded readings keep the returned construction as
their original value owner.
-/
private def CollarInnerReadings (polygon : BranchOverlaps.ParameterPath.Polygon path)
    {directions : polygon.CornerDirections} (collar : polygon.Collar directions)
    (charted : collar.ChartContains polygon) (packet : CollarInnerPacket polygon collar) : Prop :=
    let filled := packet.2.1
    let mapped := Collar.InnerFilling.inCollar polygon collar filled
    let closed := packet.2.2.1.val
    let sewn := packet.2.2.2.1
    let paired := packet.2.2.2.2.2.1
    (∀ face : Fin (collar.count - 3 + 1),
      mapped.faces face =
        VertexSewing.OrientedTriangle.map IndexedQuadrilaterals.innerIndex (filled.val.1.val.faces face) ∧
      0 < Rational.Affine.Triangle.determinant
        (collar.vertex polygon (mapped.faces face).first)
        (collar.vertex polygon (mapped.faces face).second)
        (collar.vertex polygon (mapped.faces face).third)) ∧
    (mapped.boundary =
        (collar.innerBoundary polygon).reverse.map Stokes.OrientedEdge.reverse ∧
      mapped.internalEdges =
        filled.val.1.val.internalEdges.map (VertexSewing.OrientedEdge.map IndexedQuadrilaterals.innerIndex) ∧
      closed.boundary = collar.outerBoundary polygon ∧
      Rational.Triangulation.FaceIntersections (collar.vertex polygon) closed ∧
      sewn.2.patch.faceIndices.length = 2 * collar.count + (collar.count - 3 + 1) ∧
      sewn.2.patch.cut.boundary.length = 2 * collar.count + (collar.count - 3 + 1) + 2 ∧
      Stokes.EdgeReordering (paired.val.boundary.map
        (VertexSewing.OrientedEdge.map sewn.2.patch.cut.vertexLabels)) closed.boundary ∧
      paired.val.pairs.length = collar.count ∧
      ∀ first last : Fin sewn.2.patch.cut.count,
        first ∈ sewn.2.patch.cut.boundary.map Stokes.OrientedEdge.start →
        last ∈ sewn.2.patch.cut.boundary.map Stokes.OrientedEdge.start →
        (PairVertexJoin paired.val.pairs first last ↔
          sewn.2.patch.cut.vertexLabels first = sewn.2.patch.cut.vertexLabels last)) ∧
    (∀ (face : Fin (collar.count - 3 + 1)) (side : Fin 3) (outer inner edgeTime : Fraction.Rational)
      (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1)
      (edgeUnit : 0 ≤ edgeTime ∧ edgeTime ≤ 1),
      let facePrepared := Collar.InnerFilling.prepareFace overlaps polygon collar filled charted
        face outer inner outerUnit innerUnit
      let edgePrepared := Collar.InnerFilling.prepareEdge overlaps polygon collar filled charted
        face side edgeTime edgeUnit
      let jet := overlaps.cap.jet facePrepared.2 edgePrepared.2
      (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
          (Collar.InnerFilling.facePoint polygon collar filled face outer inner) ∧
        (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
          (Collar.InnerFilling.edgePoint polygon collar filled face side edgeTime) ∧
        facePrepared.2.image.2 = CoherentNamed.Coherence.exact
          (Collar.InnerFilling.facePoint polygon collar filled face outer inner) ∧
        edgePrepared.2.image.2 = CoherentNamed.Coherence.exact
          (Collar.InnerFilling.edgePoint polygon collar filled face side edgeTime) ∧
        ∀ stage : Nat, 1 ≤ Gaussian.Basic.Canonical.normSq (jet.trace.certificate stage).slope +
          Gaussian.Basic.Canonical.normSq (jet.sheetTrace.certificate stage).slope)

/-- Every retained collar construction admits its original inner face and edge programs in the same branch chart.

Both concrete curve factories return this exact construction interface.
The regression reads their saved filling and query word, checks its
mapped signed incidence and exact final outer boundary, and uses two
prepared points with the original cap's cached jet coefficient. No filling
or collar worker is rerun.
-/
private theorem collar_inner_readings (polygon : BranchOverlaps.ParameterPath.Polygon path)
    {directions : polygon.CornerDirections} (collar : polygon.Collar directions)
    (charted : collar.ChartContains polygon) (packet : CollarInnerPacket polygon collar) :
    CollarInnerReadings polygon collar charted packet := by
  let queries := packet.1
  let filled := packet.2.1
  constructor
  · intro face
    exact ⟨Collar.InnerFilling.inCollar_faces polygon collar filled face,
      Collar.InnerFilling.inCollar_positive polygon collar filled face⟩
  · constructor
    · exact ⟨Collar.InnerFilling.inCollar_boundary_eq polygon collar
        (queries.val.2.word polygon collar queries.val.1)
        (queries.val.2.word_eq polygon collar queries.val.1) filled,
      Collar.InnerFilling.inCollar_internalEdges polygon collar filled,
      packet.2.2.1.property.2.2, packet.2.2.1.property.2.1,
      packet.2.2.2.1.2.face_count, packet.2.2.2.1.2.boundaryCount,
      packet.2.2.2.2.2.1.property.1, packet.2.2.2.2.2.1.property.2.1,
      packet.2.2.2.2.2.1.property.2.2⟩
    · intro face side outer inner edgeTime outerUnit innerUnit edgeUnit
      let facePrepared := Collar.InnerFilling.prepareFace overlaps polygon collar filled charted
        face outer inner outerUnit innerUnit
      let edgePrepared := Collar.InnerFilling.prepareEdge overlaps polygon collar filled charted
        face side edgeTime edgeUnit
      exact ⟨facePrepared.1, edgePrepared.1, facePrepared.2.parameter_eq, edgePrepared.2.parameter_eq,
        fun stage => overlaps.cap.chart_regular (overlaps.cap.jet facePrepared.2 edgePrepared.2) stage⟩

end InnerFillingReadings

end

/-- Construct the actual cubic polygon's positive collar and retain its computed inner cap.

One original direction bank supplies the paid mesh below the requested
width. Neighboring pieces meet along their original seams and each face
pair along its diagonal. Every filled face stays in the original branch
chart, excludes the returned inner cap, and avoids nonneighboring pieces.
The same retained inner edges form an embedded closed polygon with the
original outer boundary’s raw coordinate winding. The actual cancelled boundary
contains precisely the original outer and inner side families. An arbitrary internal
seam query retains both actual curve programs from one shared point cache.
The same mesh constructs vertex-preserving routes between any two incident faces.
Its retained sewing covers every face once and supplies the exact cut-boundary count.
The same cut pairing retains its sole pair and exact original physical boundary.
That pair identifies exactly the active vertex fibers and represents every original vertex.
Its four cut endpoints are distinct, and every original vertex has a physical boundary source.
The same cut retains two nonempty original boundary paths with closed surface projections.
Their retained projections form two certified cycles with the same complete physical incidence.
Both follow the original outer and inner cyclic orders, with their component assignment retained by the proof.
Every original vertex constructs its complete oriented link with actual exposed boundary sides.
Filled faces meet precisely through their original indexed common corners and opposite shared edges.
Distinct retained vertex indices have distinct actual parameter coordinates.
The anchored reversed inner word retains the same original coordinate embedding.
The same automatic collar builder certifies one positive circuit of that word.
Its returned positive inner-edge clearance is retained with the same collar.
The same result stores the inner word, its query directions and common positive width.
Its existing finite ear worker returns a retained successful filling of that inner word.
The same result retains its computed collar-plus-filling mesh with exact
contacts and outer boundary, then completes its sewing from the same
already assembled collar patch and the original filling triangles.
-/
private def quintic_hole_packet_positive_collar
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (separated : BranchOverlaps.ParameterPath.Separation overlaps requested)
    (polygon : separated.path.Polygon) (ceiling : Fraction.Rational) (positive : 0 < ceiling)
    (seam : Fin (2 * polygon.joinedReadings.length)) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    CollarConstruction polygon ceiling seam time := by
  let directions := polygon.cornerDirections separated
  let inner := overlaps.innerCap
  let certified := BranchOverlaps.ParameterPath.Polygon.Collar.buildSeparated overlaps separated
    polygon directions inner ceiling positive
  let built := certified.1
  let collarConnected := fun vertex first last firstAt lastAt =>
    built.val.vertexConnection polygon vertex first last firstAt lastAt
  let sewn := built.val.sew polygon
  let cut := built.val.pairCut polygon sewn
  let paths := built.val.splitCut polygon sewn cut
  let cycles := built.val.boundaryCycles polygon sewn cut paths
  refine ⟨directions, inner, ⟨built.val, built.property.1, fun index => built.val.faceArea_positive polygon index,
    built.val.seam_sides polygon, built.val.adjacent_intersections polygon,
    built.val.diagonal_intersections polygon, built.property.2.1, built.property.2.2.1,
    built.property.2.2.2.1, built.property.2.2.2.2.1, built.property.2.2.2.2.2.1,
    built.val.boundary_complete polygon, built.val.simple_boundary polygon,
      built.val.face_intersections polygon built.property.2.2.1,
      built.val.vertex_injective polygon (separated.embedded polygon) built.property.2.2.1,
      built.property.2.2.2.2.1.word polygon built.val,
      built.property.2.2.2.2.2.2 (by decide : 2 ≤ 3)⟩, ?_⟩
  refine ⟨collarConnected,
    (fun vertex => built.val.boundaryLink polygon vertex),
    ⟨sewn, sewn.2.face_count, sewn.2.boundaryCount⟩, ?_⟩
  refine ⟨cut, ?_⟩
  refine ⟨paths, ?_⟩
  refine ⟨⟨cycles, built.val.cycle_order polygon cycles.val cycles.cycles_eq⟩, ?_⟩
  refine ⟨prepareSeam overlaps polygon built.val built.property.2.2.2.1 seam time unit,
    ⟨certified.2, ?_, ?_⟩, ?_⟩
  · exact fun vertex => certified.2.2.positive_side_pair polygon built.val certified.2.1 inner
      built.property.2.1 (built.property.2.2.2.2.2.2 (by decide)) vertex
  · exact fun query off => certified.2.2.query_eq_zero_or_four polygon built.val certified.2.1 inner
      built.property.2.1 (built.property.2.2.2.2.2.2 (by decide)) query off
  · let word := certified.2.2.word polygon built.val certified.2.1
    have word_eq := certified.2.2.word_eq polygon built.val certified.2.1
    let filled := built.val.prepareInner polygon word word_eq built.property.2.2.2.2.1
      inner built.property.2.1 (built.property.2.2.2.2.2.2 (by decide))
    let closed := Collar.InnerFilling.closeBoundary polygon built.val word word_eq filled
    let completed := Collar.InnerFilling.sew polygon built.val certified.2.1 certified.2.2
      inner built.property.2.1 (built.property.2.2.2.2.2.2 (by decide)) built.property.2.2.1
      word word_eq filled closed rfl sewn
    let vertexPrepared := Collar.InnerFilling.prepareVertices polygon built.val word word_eq filled
      (Eq.mpr (congrArg (fun values : Purelib.Data.Vector (Fin polygon.joinedReadings.length)
        (built.val.count - 3 + 3) => Rational.Polygon.Boundary.Embedded
          (Nat.zero_lt_succ (built.val.count - 3 + 2)) (fun index => built.val.inner (values index))) word_eq)
        (built.property.2.2.2.2.1.word polygon built.val))
      closed rfl collarConnected
    let paired := Collar.InnerFilling.pairCut polygon built.val certified.2.1 certified.2.2
      inner built.property.2.1 (built.property.2.2.2.2.2.2 (by decide)) built.property.2.2.1
      word word_eq filled closed rfl completed vertexPrepared.2.2
    let endpoints := BoundaryCurve.EndpointBank.ofPolygon polygon built.val.count built.val.count_eq
    let endpointRequest := BoundaryCurve.EndpointBank.directionRequest separated.path polygon endpoints
      separated.directions.refineSeams separated.path_eq
    refine ⟨filled, ⟨closed, rfl, ?_, ?_⟩, completed, vertexPrepared, paired,
      ⟨endpoints, rfl⟩, endpointRequest⟩
    · exact Collar.InnerFilling.closeBoundary_intersections polygon built.val certified.2.1 certified.2.2
        inner built.property.2.1 (built.property.2.2.2.2.2.2 (by decide)) built.property.2.2.1
        word word_eq filled
    · exact Collar.InnerFilling.closeBoundary_boundary polygon built.val word word_eq filled

/-- Construct the actual double-cover polygon's positive collar and retain its computed inner cap.

One original direction bank supplies the paid mesh below the requested
width. Neighboring pieces meet along their original seams and each face
pair along its diagonal. Every filled face stays in the original branch
chart, excludes the returned inner cap, and avoids nonneighboring pieces.
The same retained inner edges form an embedded closed polygon with the
original outer boundary’s raw coordinate winding. The actual cancelled boundary
contains precisely the original outer and inner side families. An arbitrary internal
seam query retains both actual curve programs from one shared point cache.
The same mesh constructs vertex-preserving routes between any two incident faces.
Its retained sewing covers every face once and supplies the exact cut-boundary count.
The same cut pairing retains its sole pair and exact original physical boundary.
That pair identifies exactly the active vertex fibers and represents every original vertex.
Its four cut endpoints are distinct, and every original vertex has a physical boundary source.
The same cut retains two nonempty original boundary paths with closed surface projections.
Their retained projections form two certified cycles with the same complete physical incidence.
Both follow the original outer and inner cyclic orders, with their component assignment retained by the proof.
Every original vertex constructs its complete oriented link with actual exposed boundary sides.
Filled faces meet precisely through their original indexed common corners and opposite shared edges.
Distinct retained vertex indices have distinct actual parameter coordinates.
The anchored reversed inner word retains the same original coordinate embedding.
The same automatic collar builder certifies one positive circuit of that word.
Its returned positive inner-edge clearance is retained with the same collar.
The same result stores the inner word, its query directions and common positive width.
Its existing finite ear worker returns a retained successful filling of that inner word.
The same result retains its computed collar-plus-filling mesh with exact
contacts and outer boundary, then completes its sewing from the same
already assembled collar patch and the original filling triangles.
-/
private def quartic_double_hole_packet_positive_collar
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : original.lift.Cycle base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (separated : BranchOverlaps.ParameterPath.Separation overlaps requested)
    (polygon : separated.path.Polygon) (ceiling : Fraction.Rational) (positive : 0 < ceiling)
    (seam : Fin (2 * polygon.joinedReadings.length)) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    CollarConstruction polygon ceiling seam time := by
  let directions := polygon.cornerDirections separated
  let inner := overlaps.innerCap
  let certified := BranchOverlaps.ParameterPath.Polygon.Collar.buildSeparated overlaps separated
    polygon directions inner ceiling positive
  let built := certified.1
  let collarConnected := fun vertex first last firstAt lastAt =>
    built.val.vertexConnection polygon vertex first last firstAt lastAt
  let sewn := built.val.sew polygon
  let cut := built.val.pairCut polygon sewn
  let paths := built.val.splitCut polygon sewn cut
  let cycles := built.val.boundaryCycles polygon sewn cut paths
  refine ⟨directions, inner, ⟨built.val, built.property.1, fun index => built.val.faceArea_positive polygon index,
    built.val.seam_sides polygon, built.val.adjacent_intersections polygon,
    built.val.diagonal_intersections polygon, built.property.2.1, built.property.2.2.1,
    built.property.2.2.2.1, built.property.2.2.2.2.1, built.property.2.2.2.2.2.1,
    built.val.boundary_complete polygon, built.val.simple_boundary polygon,
      built.val.face_intersections polygon built.property.2.2.1,
      built.val.vertex_injective polygon (separated.embedded polygon) built.property.2.2.1,
      built.property.2.2.2.2.1.word polygon built.val,
      built.property.2.2.2.2.2.2 (by decide : 2 ≤ 2)⟩, ?_⟩
  refine ⟨collarConnected,
    (fun vertex => built.val.boundaryLink polygon vertex),
    ⟨sewn, sewn.2.face_count, sewn.2.boundaryCount⟩, ?_⟩
  refine ⟨cut, ?_⟩
  refine ⟨paths, ?_⟩
  refine ⟨⟨cycles, built.val.cycle_order polygon cycles.val cycles.cycles_eq⟩, ?_⟩
  refine ⟨prepareSeam overlaps polygon built.val built.property.2.2.2.1 seam time unit,
    ⟨certified.2, ?_, ?_⟩, ?_⟩
  · exact fun vertex => certified.2.2.positive_side_pair polygon built.val certified.2.1 inner
      built.property.2.1 (built.property.2.2.2.2.2.2 (by decide)) vertex
  · exact fun query off => certified.2.2.query_eq_zero_or_four polygon built.val certified.2.1 inner
      built.property.2.1 (built.property.2.2.2.2.2.2 (by decide)) query off
  · let word := certified.2.2.word polygon built.val certified.2.1
    have word_eq := certified.2.2.word_eq polygon built.val certified.2.1
    let filled := built.val.prepareInner polygon word word_eq built.property.2.2.2.2.1
      inner built.property.2.1 (built.property.2.2.2.2.2.2 (by decide))
    let closed := Collar.InnerFilling.closeBoundary polygon built.val word word_eq filled
    let completed := Collar.InnerFilling.sew polygon built.val certified.2.1 certified.2.2
      inner built.property.2.1 (built.property.2.2.2.2.2.2 (by decide)) built.property.2.2.1
      word word_eq filled closed rfl sewn
    let vertexPrepared := Collar.InnerFilling.prepareVertices polygon built.val word word_eq filled
      (Eq.mpr (congrArg (fun values : Purelib.Data.Vector (Fin polygon.joinedReadings.length)
        (built.val.count - 3 + 3) => Rational.Polygon.Boundary.Embedded
          (Nat.zero_lt_succ (built.val.count - 3 + 2)) (fun index => built.val.inner (values index))) word_eq)
        (built.property.2.2.2.2.1.word polygon built.val))
      closed rfl collarConnected
    let paired := Collar.InnerFilling.pairCut polygon built.val certified.2.1 certified.2.2
      inner built.property.2.1 (built.property.2.2.2.2.2.2 (by decide)) built.property.2.2.1
      word word_eq filled closed rfl completed vertexPrepared.2.2
    let endpoints := BoundaryCurve.EndpointBank.ofPolygon polygon built.val.count built.val.count_eq
    let endpointRequest := BoundaryCurve.EndpointBank.directionRequest separated.path polygon endpoints
      separated.directions.refineSeams separated.path_eq
    refine ⟨filled, ⟨closed, rfl, ?_, ?_⟩, completed, vertexPrepared, paired,
      ⟨endpoints, rfl⟩, endpointRequest⟩
    · exact Collar.InnerFilling.closeBoundary_intersections polygon built.val certified.2.1 certified.2.2
        inner built.property.2.1 (built.property.2.2.2.2.2.2 (by decide)) built.property.2.2.1
        word word_eq filled
    · exact Collar.InnerFilling.closeBoundary_boundary polygon built.val word word_eq filled

end

end TestPurelib.Curves.Superelliptic.Inputs
