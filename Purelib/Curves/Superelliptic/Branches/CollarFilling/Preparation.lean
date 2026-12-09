module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement.Common
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Occurrences
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Points
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Queries
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Sewing
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Coverage
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Map
import Purelib.Data.Vector.Basic

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! One saved separated collar supplies its original analytic caches, actual
outer-only refinement and same successful inner filling. The common-depth
ordinary values are supplied once, and the final global Indexed result
uses the same saved closure and one structural label map. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Boundary
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

open BoundaryCurve
open ParameterPath.SpatialRefinement (FineWords)
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace Collar.SeparatedBalancedPreparation

open LiftedMeshes.VertexPreparation.Collars (LabelRow)

/-- Transport the bound of one actual original word along the original collar identity. -/
private theorem word_transport {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
    (polygon : Polygon path) {directions : polygon.CornerDirections}
    {first last : Collar polygon directions} (same : first = last)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (first.count - 3 + 3))
    (reading : values = innerWord polygon first) :
    Eq.ndrec (motive := fun collar : Collar polygon directions =>
      Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)) values same =
        innerWord polygon last := by
  cases same
  exact reading

/-- Fill the same saved query word after transporting only its original collar bound. -/
private def prepareInnerAt {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (inner : InnerCap overlaps) (ceiling : Fraction.Rational)
    (checked : SeparatedPreparation polygon directions inner ceiling)
    (same : checked.1.val = collar) (atLeastTwo : 2 ≤ sheets) : InnerData polygon collar := by
  let originalWord := checked.2.2.word polygon checked.1.val checked.2.1
  have originalRead := checked.2.2.word_eq polygon checked.1.val checked.2.1
  let values := Eq.ndrec (motive := fun actual : Collar polygon directions =>
    Data.Vector (Fin polygon.joinedReadings.length) (actual.count - 3 + 3)) originalWord same
  have valuesRead : values = innerWord polygon collar := word_transport polygon same originalWord originalRead
  have outside : OutsideInnerCap polygon collar inner :=
    Eq.mp (congrArg (fun actual : Collar polygon directions => OutsideInnerCap polygon actual inner) same)
      checked.1.property.2.1
  have embedded : InnerEmbedded polygon collar :=
    Eq.mp (congrArg (fun actual : Collar polygon directions => InnerEmbedded polygon actual) same)
      checked.1.property.2.2.2.2.1
  have winding : InnerWordWinding polygon collar :=
    Eq.mp (congrArg (fun actual : Collar polygon directions => InnerWordWinding polygon actual) same)
      (checked.1.property.2.2.2.2.2.2 atLeastTwo)
  let filled := collar.prepareInner polygon values valuesRead embedded inner outside winding
  exact ⟨⟨values, valuesRead⟩, filled⟩


namespace PreparedCapAt

variable {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : Polygon path} {directions : polygon.CornerDirections} {collar : Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}


/-- Pointwise equal endpoint maps have the same reading on an actual supplied edge word. -/
private theorem edgeList_map_of_pointwise {source target : Nat}
    (first last : Fin source → Fin target) (same : ∀ vertex, first vertex = last vertex)
    (word : List (Stokes.OrientedEdge source)) :
    word.map (VertexSewing.OrientedEdge.map first) = word.map (VertexSewing.OrientedEdge.map last) :=
  Map.map_congr_left (fun edge _member =>
    congrArg₂ Stokes.OrientedEdge.mk (same edge.start) (same edge.finish))

/-- The saved Indexed boundary reorders to the complete opposite finer inward hole word.

The same retained FineWords and family lift supply every occurrence and
sheet. Its original complete coverage law preserves all multiplicities;
no endpoint join or membership-only argument replaces that ordering.
-/
theorem boundary_reordering
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole) :
    Stokes.EdgeReordering prepared.indexed.triangulation.boundary
      (((Exteriors.HoleBoundary.indexedEdges fineBoundary fineIdentified).map
        (VertexSewing.OrientedEdge.map (Fin.castAdd blockTotal))).reverse.map
          Stokes.OrientedEdge.reverse) := by
  let outer := subdivisionTail prepared
  let filling := SubdivisionTail.fillingTail outer
  let closure := FillingTail.closureTail filling
  let labelled := ClosureTail.labelledResult closure
  let words := outer.words
  let labels := labelled.2.1
  let result := labelled.2.2
  let localCount := collar.count
  let word := (List.ofFn (fun source : Fin cycle.edges.length =>
    List.ofFn (fun position : Fin words.count =>
      let selected := words.get source
      let host := selected.hosts.get (Fin.cast selected.hosts_count.symm position)
      VertexSewing.OrientedEdge.map (fun vertex => Fin.castAdd localCount
        (fineIdentified.cellMap (boundary.occurrence selected.source.position).face vertex))
          host.edge))).flatten
  let original := word.reverse.map Stokes.OrientedEdge.reverse
  let lift := fun vertex : Fin (fineVertices.count + localCount) =>
    Fin.cast (congrArg (Nat.add fineVertices.count) blockTotal_eq.symm)
      (Fin.Family.lift fineVertices.count blockCount blockSizes block
        (Fin.cast (congrArg (Nat.add fineVertices.count) blockSize_eq) vertex))
  have mapRead : original.map (VertexSewing.OrientedEdge.map labels.1.val) =
      original.map (VertexSewing.OrientedEdge.map lift) :=
    edgeList_map_of_pointwise labels.1.val lift labels.1.property original
  have boundaryRead : prepared.indexed.triangulation.boundary =
      original.map (VertexSewing.OrientedEdge.map lift) := result.2.property.2.1.trans mapRead
  have order := words.host_word_opposite_lift_reordering fineBoundary fineIdentified
    localCount blockCount blockSizes block blockSize_eq blockTotal blockTotal_eq
  exact Eq.mpr (congrArg (fun first => Stokes.EdgeReordering first
    (((Exteriors.HoleBoundary.indexedEdges fineBoundary fineIdentified).map
      (VertexSewing.OrientedEdge.map (Fin.castAdd blockTotal))).reverse.map
        Stokes.OrientedEdge.reverse)) boundaryRead) order

end PreparedCapAt

/-- Assemble the same complete retained cap fields without substituting their producing let stages.

Every argument is the actual original field with its original defining
readback. The result uses the unchanged dependent tuple spine and adds
no cached value, constructor search or geometric condition.
-/
private def assembleCapAt {budget : Fraction.Rational}
    (path : ParameterPath overlaps budget) (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (common : Nat) (fine : CellMeshes.Refinement cells (cells.depth + common))
    (fineExteriors : CellMeshes.Refinement.Exteriors fine)
    (fineVertices : CellMeshes.Refinement.VertexBank fine)
    {fineSewing : fineExteriors.Sewing} (fineIdentified : fineSewing.Vertices fineVertices)
    (blockCount : Nat) (blockSizes : Nat → Nat) (blockTotal : Nat)
    (blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes) (block : Fin blockCount)
    (blockSize_eq : collar.count = blockSizes block.val) :
  let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  let large := (Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm
  let extra := common - path.sampling.depth
  (bank : {actual : EndpointBank polygon // actual = EndpointBank.ofPolygon polygon collar.count collar.count_eq}) →
  (oldPoints : Collar.VertexPoints polygon collar bank.val) →
  (interior : {value : Nat // value + 1 = 2 ^ extra}) →
  (saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}) →
  (indexed : {actual : OuterSubdivision polygon extra saved //
    actual = prepareOuterSubdivision polygon extra saved}) →
  (spatial : ParameterPath.SpatialRefinement path extra) →
  (points : OuterSubdivision.NewOuterPoints polygon indexed.val spatial) →
  (words : FineWords path common spatial fine fineExteriors) →
  (inner : InnerData polygon collar) →
  (rows : CyclicOuterRefinement positive interior.val) →
  (cut : {actual : SewnPatch rows.mesh.faces // actual = rows.sewRows.val}) →
  (pair : {actual :
    (first : {split : BoundarySplit cut.val.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior.val ⟨0, positive⟩}) ×
      {second : BoundarySplit first.val.rest // second.edge =
        (CyclicOuterRefinement.sourceRadial interior.val ⟨0, positive⟩).reverse} //
      actual = rows.closingPair cut.val cut.property}) →
  (cancelled : {actual : EdgeCancellation cut.val.boundary //
    actual = rows.closingCancellation large cut.val cut.property pair.val pair.property}) →
  (inward : {actual : Stokes.Triangulation (refinedVertexCount collar.count interior.val)
      (collar.count - 3 + 1) // actual = InnerFilling.inRefinement polygon collar inner.2 interior.val}) →
  (outerEdges : {actual : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior.val)) //
    actual = refinedOuterBoundary positive interior.val}) →
  (innerEdges : {actual : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior.val)) //
    actual = retainedInnerBoundary positive interior.val}) →
  (sourceFaces : Data.Vector (Stokes.OrientedTriangle (refinedVertexCount collar.count interior.val))
    (Fin.Family.total collar.count (fun _ => interior.val + 2) + (collar.count - 3 + 1))) →
  (closed : {actual : Stokes.Triangulation (refinedVertexCount collar.count interior.val)
      (Fin.Family.total collar.count (fun _ => interior.val + 2) + (collar.count - 3 + 1)) //
    actual = InnerFilling.closeRefinedBoundary polygon collar inner.1.val inner.1.property inner.2 interior.val rows
      cut.val cut.property pair.val pair.property cancelled.val cancelled.property inward.val inward.property
      outerEdges.val innerEdges.val outerEdges.property innerEdges.property ∧
    ∀ face, actual.faces face = sourceFaces face}) →
  (localLabels : {actual : Data.Vector (Fin (fineVertices.count + collar.count))
      (refinedVertexCount collar.count interior.val) //
    actual = OuterSubdivision.NewOuterPoints.commonLabels polygon collar.count collar.count_eq
      interior.val interior.property indexed.val indexed.property spatial points words fineIdentified}) →
  (globalLabels : LabelRow fineVertices.count blockCount blockSizes blockTotal blockTotal_eq block
    collar.count blockSize_eq (refinedVertexCount collar.count interior.val) localLabels.val) →
  (mapped : IndexedResult closed.val sourceFaces globalLabels.2.val
    (((List.ofFn (fun source : Fin cycle.edges.length => List.ofFn (fun position : Fin words.count =>
      let selected := words.get source
      let host := selected.hosts.get (Fin.cast selected.hosts_count.symm position)
      VertexSewing.OrientedEdge.map (fun vertex => Fin.castAdd collar.count
        (fineIdentified.cellMap (boundary.occurrence selected.source.position).face vertex))
          host.edge))).flatten.reverse.map
      Stokes.OrientedEdge.reverse).map (VertexSewing.OrientedEdge.map globalLabels.1.val))) →
  PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq := by
  intro positive large extra bank oldPoints interior saved indexed spatial points words inner rows cut pair
    cancelled inward outerEdges innerEdges sourceFaces closed localLabels globalLabels mapped
  exact ⟨⟨bank, oldPoints, interior,
    ⟨saved, indexed, spatial, points, words,
      ⟨inner, rows, cut, pair, cancelled,
        ⟨inward, outerEdges, innerEdges, sourceFaces, closed,
          ⟨localLabels, globalLabels, mapped⟩⟩⟩⟩⟩⟩

/-- Continue the same cap preparation from its supplied original owners and saved initial fields.

The bank, old points and interior receipt are actual supplied values.
The original checked collar supplies the same inner word and filling;
all remaining producers retain their original order and feed the exact
actual-stage assembler without projecting a separated preparation.
-/
private def prepareCapAt {budget : Fraction.Rational}
    (path : ParameterPath overlaps budget) (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (atLeastTwo : 2 ≤ sheets)
    (common : Nat) (within : path.sampling.depth ≤ common)
    (fine : CellMeshes.Refinement cells (cells.depth + common))
    (fineExteriors : CellMeshes.Refinement.Exteriors fine)
    (fineVertices : CellMeshes.Refinement.VertexBank fine)
    {fineSewing : fineExteriors.Sewing} (fineIdentified : fineSewing.Vertices fineVertices)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (refines : CellMeshes.Refinement.RefinesSides refined fine)
    (blockCount : Nat) (blockSizes : Nat → Nat) (blockTotal : Nat)
    (blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes) (block : Fin blockCount)
    (blockSize_eq : collar.count = blockSizes block.val)
    (bank : {actual : EndpointBank polygon // actual = EndpointBank.ofPolygon polygon collar.count collar.count_eq})
    (oldPoints : Collar.VertexPoints polygon collar bank.val)
    (interior : Nat) (interiorRead : interior + 1 = 2 ^ (common - path.sampling.depth))
    (innerCap : InnerCap overlaps)
    (checked : SeparatedPreparation polygon directions innerCap collar.width)
    (checked_collar : checked.1.val = collar) (embedded : polygon.Embedded) :
    PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq := by
  let count := collar.count
  let shared := fineVertices.count
  let extra := common - path.sampling.depth
  let saved := prepareSubdivision polygon count collar.count_eq
  let indexed := prepareOuterSubdivision polygon extra saved
  let spatial := path.refineSpatial extra
  let points := OuterSubdivision.prepareNewOuterPoints polygon indexed spatial
  let words := ParameterPath.SpatialRefinement.prepareFineWords path common within spatial fine fineExteriors refines
  let inner := prepareInnerAt polygon collar innerCap collar.width checked checked_collar atLeastTwo
  let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  let large := (Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm
  let rows := refineCyclicOuter positive interior
  let cut := rows.sewRows.val
  let pair := rows.closingPair cut rfl
  let cancelled := rows.closingCancellation large cut rfl pair rfl
  let inward := InnerFilling.inRefinement polygon collar inner.2 interior
  let outerEdges := refinedOuterBoundary positive interior
  let innerEdges := retainedInnerBoundary positive interior
  let closure := InnerFilling.prepareRefinedBoundary polygon collar inner.1.val inner.1.property inner.2 interior
    rows cut rfl pair rfl cancelled rfl inward rfl outerEdges innerEdges rfl rfl
  let sourceFaces := closure.1
  let closed := closure.2.val
  have closedRead : closed = InnerFilling.closeRefinedBoundary polygon collar inner.1.val inner.1.property inner.2
      interior rows cut rfl pair rfl cancelled rfl inward rfl outerEdges innerEdges rfl rfl :=
    InnerFilling.prepareRefinedBoundary_mesh polygon collar inner.1.val inner.1.property inner.2 interior
      rows cut rfl pair rfl cancelled rfl inward rfl outerEdges innerEdges rfl rfl
  let localLabels := OuterSubdivision.NewOuterPoints.commonLabels polygon count collar.count_eq interior
    interiorRead indexed rfl spatial points words fineIdentified
  let globalLabels := LiftedMeshes.VertexPreparation.Collars.prepareRow shared blockCount blockSizes
    blockTotal blockTotal_eq block count blockSize_eq (refinedVertexCount count interior) localLabels
  let mapped := InnerFilling.mapToCommon polygon collar inner.1.val inner.1.property inner.2 interior rows cut rfl
    pair rfl cancelled rfl inward rfl outerEdges innerEdges rfl rfl closed closedRead sourceFaces closure.2.property
    indexed rfl interiorRead spatial points words fineIdentified retains embedded localLabels rfl
    (shared + blockTotal) globalLabels.1.val globalLabels.2.val globalLabels.2.property
  exact assembleCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq bank oldPoints ⟨interior, interiorRead⟩
    saved ⟨indexed, rfl⟩ spatial points words inner rows ⟨cut, rfl⟩ ⟨pair, rfl⟩ ⟨cancelled, rfl⟩
    ⟨inward, rfl⟩ ⟨outerEdges, rfl⟩ ⟨innerEdges, rfl⟩ sourceFaces
    ⟨closed, closedRead, closure.2.property⟩ ⟨localLabels, rfl⟩ globalLabels mapped

/-- Prepare one saved collar completely without rebuilding its G, path, polygon or collar.

One original endpoint bank and vertex-point pair, one spatial child bank,
one source-wise FineWords bank and one successful original inner filling
are retained. Checked cyclic rows and their selected closing pair feed
one cache-returning original closure. The actual local labels feed the
original scalar family lift once, and Common indexes the final labels
directly over that SAME original structural source-face vector.
-/
def prepareCap (G : SeparatedBalancedPreparation cycle overlaps requested) (atLeastTwo : 2 ≤ sheets)
    (common : Nat) (within : G.retainedPath.sampling.depth ≤ common)
    (fine : CellMeshes.Refinement cells (cells.depth + common))
    (fineExteriors : CellMeshes.Refinement.Exteriors fine)
    (fineVertices : CellMeshes.Refinement.VertexBank fine)
    {fineSewing : fineExteriors.Sewing} (fineIdentified : fineSewing.Vertices fineVertices)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (refines : CellMeshes.Refinement.RefinesSides refined fine)
    (blockCount : Nat) (blockSizes : Nat → Nat) (blockTotal : Nat)
    (blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes) (block : Fin blockCount)
    (blockSize_eq : G.collar.count = blockSizes block.val) :
    PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq := by
  let path := G.retainedPath
  let polygon := G.polygon
  let collar := G.collar
  let count := collar.count
  let extra := common - path.sampling.depth
  let width := 2 ^ extra
  have widthPositive : 0 < width := Nat.pow_pos (by decide)
  let interior := width - 1
  have interiorRead : interior + 1 = 2 ^ extra := Nat.sub_add_cancel (Nat.succ_le_of_lt widthPositive)
  let bank := EndpointBank.ofPolygon polygon count collar.count_eq
  let oldPoints := G.preparePoints overlaps bank
  have embedded : polygon.Embedded := by
    let property (separated : Separation overlaps requested) : Prop :=
      ∀ candidate : Polygon separated.path, candidate.Embedded
    have original : property G.separation := fun candidate => G.separation.embedded candidate
    have transported := Eq.mp (congrArg property G.separation_eq) original
    exact transported polygon
  exact prepareCapAt path polygon collar atLeastTwo common within fine fineExteriors fineVertices fineIdentified
    retains refines blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq ⟨bank, rfl⟩ oldPoints
    interior interiorRead G.inner G.result G.result_collar embedded

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
