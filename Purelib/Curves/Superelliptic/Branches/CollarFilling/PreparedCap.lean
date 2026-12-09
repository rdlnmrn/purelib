module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Sewing
public import Purelib.Topology.Surface.Boundary.BoundaryCaps
public import Purelib.Curves.Superelliptic.Branches.Collars.Labels
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Points
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition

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

/-- The same original retained inner word and its successful original filling. -/
@[expose] def InnerData {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions) : Type 2 :=
  (values : {word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) //
    word = innerWord polygon collar}) × InnerFilling polygon collar values.val

/-- An original Indexed result retains every supplied mapped face and complete signed word. -/
@[expose] def IndexedResult {source target faceCount : Nat}
    (closed : Stokes.Triangulation source faceCount)
    (sourceFaces : Data.Vector (Stokes.OrientedTriangle source) faceCount)
    (labels : Data.Vector (Fin target) source) (word : List (Stokes.OrientedEdge target)) : Type :=
  (triangles : {values : List (Stokes.OrientedTriangle target) // values.length = faceCount}) ×
    {indexed : BoundaryCaps.Indexed triangles.val //
      (∀ face : Fin faceCount, indexed.faces (Fin.cast triangles.property.symm face) =
        VertexSewing.OrientedTriangle.map labels (sourceFaces face)) ∧
      indexed.triangulation.boundary = word ∧
      indexed.triangulation.internalEdges = closed.internalEdges.map (VertexSewing.OrientedEdge.map labels)}

/-- The same supplied refined closure and its actual structural face-cache readback.

The original retained cut, cancellation, inward mesh and boundary words
are parameters. The view stores only the existing closed mesh with its
original defining equality and pointwise source-face identity.
-/
@[expose] def ClosureResult {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
    (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (cut : SewnPatch rows.mesh.faces) (same : cut = rows.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq
              collar.count_eq.symm)⟩).reverse})
    (pair_eq : pair = rows.closingPair cut same) (cancelled : EdgeCancellation cut.boundary)
    (cancelled_eq : cancelled = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = InnerFilling.inRefinement polygon collar filled interior)
    (outerEdges innerEdges : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior)))
    (outer_eq : outerEdges = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (inner_eq : innerEdges = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
        interior)
    (sourceFaces : Data.Vector (Stokes.OrientedTriangle (refinedVertexCount collar.count interior))
      (Fin.Family.total collar.count (fun _ => interior + 2) + (collar.count - 3 + 1)))
    : Type :=
  {actual : Stokes.Triangulation (refinedVertexCount collar.count interior)
      (Fin.Family.total collar.count (fun _ => interior + 2) + (collar.count - 3 + 1)) //
    actual = InnerFilling.closeRefinedBoundary polygon collar values word_eq filled interior rows
      cut same pair pair_eq cancelled cancelled_eq inward inward_eq
      outerEdges innerEdges outer_eq inner_eq ∧
    ∀ face, actual.faces face = sourceFaces face}

/-- The same local labels, retained global lift and original indexed closure result.

This view is exactly the original final three dependent tuple fields.
Its final signed word uses the same supplied FineWords hosts and lift;
no label vector, mapped face cache or Indexed value is reconstructed.
-/
@[expose] def LabelledResult {budget : Fraction.Rational}
    (path : ParameterPath overlaps budget) (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (common : Nat) (fine : CellMeshes.Refinement cells (cells.depth + common))
    (fineExteriors : CellMeshes.Refinement.Exteriors fine)
    (fineVertices : CellMeshes.Refinement.VertexBank fine)
    {fineSewing : fineExteriors.Sewing} (fineIdentified : fineSewing.Vertices fineVertices)
    (blockCount : Nat) (blockSizes : Nat → Nat) (blockTotal : Nat)
    (blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes) (block : Fin blockCount)
    (blockSize_eq : collar.count = blockSizes block.val)
    (interior : {value : Nat // value + 1 = 2 ^ (common - path.sampling.depth)})
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (indexed : {actual : OuterSubdivision polygon (common - path.sampling.depth) saved //
      actual = prepareOuterSubdivision polygon (common - path.sampling.depth) saved})
    (spatial : ParameterPath.SpatialRefinement path (common - path.sampling.depth))
    (points : OuterSubdivision.NewOuterPoints polygon indexed.val spatial)
    (words : FineWords path common spatial fine fineExteriors)
    (sourceFaces : Data.Vector (Stokes.OrientedTriangle (refinedVertexCount collar.count interior.val))
      (Fin.Family.total collar.count (fun _ => interior.val + 2) + (collar.count - 3 + 1)))
    (closed : Stokes.Triangulation (refinedVertexCount collar.count interior.val)
      (Fin.Family.total collar.count (fun _ => interior.val + 2) + (collar.count - 3 + 1))) : Type :=
  (localLabels : {actual : Data.Vector (Fin (fineVertices.count + collar.count))
      (refinedVertexCount collar.count interior.val) //
    actual = OuterSubdivision.NewOuterPoints.commonLabels polygon collar.count collar.count_eq
      interior.val interior.property indexed.val indexed.property spatial points words fineIdentified}) ×
  (globalLabels : LabelRow fineVertices.count blockCount blockSizes blockTotal blockTotal_eq block
    collar.count blockSize_eq (refinedVertexCount collar.count interior.val) localLabels.val) ×
  IndexedResult closed sourceFaces globalLabels.2.val
    (((List.ofFn (fun source : Fin cycle.edges.length => List.ofFn (fun position : Fin words.count =>
      let selected := words.get source
      let host := selected.hosts.get (Fin.cast selected.hosts_count.symm position)
      VertexSewing.OrientedEdge.map (fun vertex => Fin.castAdd collar.count
        (fineIdentified.cellMap (boundary.occurrence selected.source.position).face vertex))
          host.edge))).flatten.reverse.map
      Stokes.OrientedEdge.reverse).map (VertexSewing.OrientedEdge.map globalLabels.1.val))

namespace LabelledResult

variable {budget : Fraction.Rational}
    {path : ParameterPath overlaps budget} {polygon : Polygon path} {directions : polygon.CornerDirections}
    {collar : Collar polygon directions}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {fineSewing : fineExteriors.Sewing} {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    {blockSize_eq : collar.count = blockSizes block.val}
    {interior : {value : Nat // value + 1 = 2 ^ (common - path.sampling.depth)}}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    {retainedSubdivision : {actual : OuterSubdivision polygon (common - path.sampling.depth) saved //
      actual = prepareOuterSubdivision polygon (common - path.sampling.depth) saved}}
    {spatial : ParameterPath.SpatialRefinement path (common - path.sampling.depth)}
    {points : OuterSubdivision.NewOuterPoints polygon retainedSubdivision.val spatial}
    {words : FineWords path common spatial fine fineExteriors}
    {sourceFaces : Data.Vector (Stokes.OrientedTriangle (refinedVertexCount collar.count interior.val))
      (Fin.Family.total collar.count (fun _ => interior.val + 2) + (collar.count - 3 + 1))}
    {closed : Stokes.Triangulation (refinedVertexCount collar.count interior.val)
      (Fin.Family.total collar.count (fun _ => interior.val + 2) + (collar.count - 3 + 1))}

/-- Read the same mapped triangle list from the supplied retained label-result suffix. -/
@[expose] def triangles
    (result : LabelledResult path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq interior retainedSubdivision
      spatial points words sourceFaces closed) :
    List (Stokes.OrientedTriangle (fineVertices.count + blockTotal)) := result.2.2.1.val

/-- Read the same Indexed value stored beside that supplied triangle list. -/
@[expose] def indexed
    (result : LabelledResult path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq interior retainedSubdivision
      spatial points words sourceFaces closed) : BoundaryCaps.Indexed result.triangles := result.2.2.2.val

/-- The supplied saved triangle list keeps its original closure face count. -/
theorem triangles_length
    (result : LabelledResult path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq interior retainedSubdivision
      spatial points words sourceFaces closed) :
    result.triangles.length = Fin.Family.total collar.count (fun _ => interior.val + 2) +
      (collar.count - 3 + 1) := result.2.2.1.property

end LabelledResult

section

variable {budget : Fraction.Rational}
  (path : ParameterPath overlaps budget) (polygon : Polygon path) {directions : polygon.CornerDirections}
  (collar : Collar polygon directions)
  (common : Nat) (fine : CellMeshes.Refinement cells (cells.depth + common))
  (fineExteriors : CellMeshes.Refinement.Exteriors fine)
  (fineVertices : CellMeshes.Refinement.VertexBank fine)
  {fineSewing : fineExteriors.Sewing} (fineIdentified : fineSewing.Vertices fineVertices)
  (blockCount : Nat) (blockSizes : Nat → Nat) (blockTotal : Nat)
  (blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes) (block : Fin blockCount)
  (blockSize_eq : collar.count = blockSizes block.val)

/-- The original five closure fields followed by the same retained label result.

The inward mesh, two words, structural face vector and checked closed mesh
keep their original tuple association and dependent owners. This exact
type view introduces no stored field, new mesh or label preparation.
-/
@[expose] def ClosureTail
    (interior : {value : Nat // value + 1 = 2 ^ (common - path.sampling.depth)})
    (saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse})
    (indexed : {actual : OuterSubdivision polygon (common - path.sampling.depth) saved //
      actual = prepareOuterSubdivision polygon (common - path.sampling.depth) saved})
    (spatial : ParameterPath.SpatialRefinement path (common - path.sampling.depth))
    (points : OuterSubdivision.NewOuterPoints polygon indexed.val spatial)
    (words : FineWords path common spatial fine fineExteriors)
    (inner : InnerData polygon collar)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior.val)
    (cut : {actual : SewnPatch rows.mesh.faces // actual = rows.sewRows.val})
    (pair : {actual :
      (first : {split : BoundarySplit cut.val.boundary // split.edge =
        CyclicOuterRefinement.sourceRadial interior.val ⟨0, (polygon.joinedReadings_pos.trans_eq
          collar.count_eq.symm)⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior.val ⟨0, (polygon.joinedReadings_pos.trans_eq
            collar.count_eq.symm)⟩).reverse} //
        actual = rows.closingPair cut.val cut.property})
    (cancelled : {actual : EdgeCancellation cut.val.boundary //
      actual = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut.val cut.property pair.val
        pair.property}) : Type :=
  (inward : {actual : Stokes.Triangulation (refinedVertexCount collar.count interior.val)
      (collar.count - 3 + 1) // actual = InnerFilling.inRefinement polygon collar inner.2 interior.val}) ×
  (outerEdges : {actual : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior.val)) //
    actual = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior.val}) ×
  ((innerEdges : {actual : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior.val)) //
    actual = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior.val}) ×
  (sourceFaces : Data.Vector (Stokes.OrientedTriangle (refinedVertexCount collar.count interior.val))
    (Fin.Family.total collar.count (fun _ => interior.val + 2) + (collar.count - 3 + 1))) ×
  (closed : ClosureResult polygon collar inner.1.val inner.1.property inner.2 interior.val rows
    cut.val cut.property pair.val pair.property cancelled.val cancelled.property inward.val inward.property
    outerEdges.val innerEdges.val outerEdges.property innerEdges.property sourceFaces) ×
  LabelledResult path polygon collar common fine fineExteriors fineVertices fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq interior indexed spatial points words
    sourceFaces closed.val)

end

namespace ClosureTail

variable {budget : Fraction.Rational}
  {path : ParameterPath overlaps budget} {polygon : Polygon path} {directions : polygon.CornerDirections}
  {collar : Collar polygon directions}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}
  {fineSewing : fineExteriors.Sewing} {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}
  {interior : {value : Nat // value + 1 = 2 ^ (common - path.sampling.depth)}}
  {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
  {indexed : {actual : OuterSubdivision polygon (common - path.sampling.depth) saved //
    actual = prepareOuterSubdivision polygon (common - path.sampling.depth) saved}}
  {spatial : ParameterPath.SpatialRefinement path (common - path.sampling.depth)}
  {points : OuterSubdivision.NewOuterPoints polygon indexed.val spatial}
  {words : FineWords path common spatial fine fineExteriors}
  {inner : InnerData polygon collar}
  {rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior.val}
  {cut : {actual : SewnPatch rows.mesh.faces // actual = rows.sewRows.val}}
  {pair : {actual :
    (first : {split : BoundarySplit cut.val.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior.val ⟨0, (polygon.joinedReadings_pos.trans_eq
        collar.count_eq.symm)⟩}) ×
      {second : BoundarySplit first.val.rest // second.edge =
        (CyclicOuterRefinement.sourceRadial interior.val ⟨0, (polygon.joinedReadings_pos.trans_eq
          collar.count_eq.symm)⟩).reverse} //
      actual = rows.closingPair cut.val cut.property}}
  {cancelled : {actual : EdgeCancellation cut.val.boundary //
    actual = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
      polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut.val cut.property pair.val
      pair.property}}

/-- Read the retained inward triangulation in the refined vertex bank. -/
@[expose] def inward
    (tail : ClosureTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
      interior saved indexed spatial points words inner rows cut pair cancelled) :
    {actual : Stokes.Triangulation (refinedVertexCount collar.count interior.val)
      (collar.count - 3 + 1) // actual = InnerFilling.inRefinement polygon collar inner.2 interior.val} :=
  tail.1

/-- Read the retained refined outer boundary edge list. -/
@[expose] def outerEdges
    (tail : ClosureTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
      interior saved indexed spatial points words inner rows cut pair cancelled) :
    {actual : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior.val)) //
      actual = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior.val} :=
  tail.2.1

/-- Read the retained inner boundary edge list. -/
@[expose] def innerEdges
    (tail : ClosureTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
      interior saved indexed spatial points words inner rows cut pair cancelled) :
    {actual : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior.val)) //
      actual = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior.val} :=
  tail.2.2.1

/-- Read the retained structural vector of closed triangulation source faces. -/
@[expose] def sourceFaces
    (tail : ClosureTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
      interior saved indexed spatial points words inner rows cut pair cancelled) :
    Data.Vector (Stokes.OrientedTriangle (refinedVertexCount collar.count interior.val))
      (Fin.Family.total collar.count (fun _ => interior.val + 2) + (collar.count - 3 + 1)) :=
  tail.2.2.2.1

/-- Read the retained checked closed triangulation on those faces. -/
@[expose] def closed
    (tail : ClosureTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
      interior saved indexed spatial points words inner rows cut pair cancelled) :
    ClosureResult polygon collar inner.1.val inner.1.property inner.2 interior.val rows
      cut.val cut.property pair.val pair.property cancelled.val cancelled.property
      tail.inward.val tail.inward.property tail.outerEdges.val tail.innerEdges.val
      tail.outerEdges.property tail.innerEdges.property tail.sourceFaces :=
  tail.2.2.2.2.1

/-- Read the same label-result suffix after the five supplied closure fields. -/
@[expose] def labelledResult
    (tail : ClosureTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
      interior saved indexed spatial points words inner rows cut pair cancelled) :
    LabelledResult path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
      interior indexed spatial points words tail.sourceFaces tail.closed.val :=
  tail.2.2.2.2.2

end ClosureTail

section

variable {budget : Fraction.Rational}
  (path : ParameterPath overlaps budget) (polygon : Polygon path) {directions : polygon.CornerDirections}
  (collar : Collar polygon directions)
  (common : Nat) (fine : CellMeshes.Refinement cells (cells.depth + common))
  (fineExteriors : CellMeshes.Refinement.Exteriors fine)
  (fineVertices : CellMeshes.Refinement.VertexBank fine)
  {fineSewing : fineExteriors.Sewing} (fineIdentified : fineSewing.Vertices fineVertices)

/-- The original five filling fields followed by their same retained closure tail.

The inner filling, row mesh, cut, pair and cancellation retain their
actual original bounds and readbacks. ClosureTail expands to their
unchanged suffix instead of adding a new tuple field.
-/
@[expose] def FillingTail
    (blockCount : Nat) (blockSizes : Nat → Nat) (blockTotal : Nat)
    (blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes) (block : Fin blockCount)
    (blockSize_eq : collar.count = blockSizes block.val)
    (interior : {value : Nat // value + 1 = 2 ^ (common - path.sampling.depth)})
    (saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse})
    (indexed : {actual : OuterSubdivision polygon (common - path.sampling.depth) saved //
      actual = prepareOuterSubdivision polygon (common - path.sampling.depth) saved})
    (spatial : ParameterPath.SpatialRefinement path (common - path.sampling.depth))
    (points : OuterSubdivision.NewOuterPoints polygon indexed.val spatial)
    (words : FineWords path common spatial fine fineExteriors) : Type 2 :=
  (inner : InnerData polygon collar) ×
  (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior.val) ×
  ((cut : {actual : SewnPatch rows.mesh.faces // actual = rows.sewRows.val}) ×
  (pair : {actual :
    (first : {split : BoundarySplit cut.val.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior.val
        ⟨0, polygon.joinedReadings_pos.trans_eq collar.count_eq.symm⟩}) ×
      {second : BoundarySplit first.val.rest // second.edge =
        (CyclicOuterRefinement.sourceRadial interior.val
          ⟨0, polygon.joinedReadings_pos.trans_eq collar.count_eq.symm⟩).reverse} //
      actual = rows.closingPair cut.val cut.property}) ×
  (cancelled : {actual : EdgeCancellation cut.val.boundary //
    actual = rows.closingCancellation
      ((Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm)
      cut.val cut.property pair.val pair.property}) ×
  ClosureTail path polygon collar common fine fineExteriors fineVertices fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
    interior saved indexed spatial points words inner rows cut pair cancelled)

end

namespace FillingTail

variable {budget : Fraction.Rational}
  {path : ParameterPath overlaps budget} {polygon : Polygon path} {directions : polygon.CornerDirections}
  {collar : Collar polygon directions}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}
  {fineSewing : fineExteriors.Sewing} {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}
  {interior : {value : Nat // value + 1 = 2 ^ (common - path.sampling.depth)}}
  {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
  {indexed : {actual : OuterSubdivision polygon (common - path.sampling.depth) saved //
    actual = prepareOuterSubdivision polygon (common - path.sampling.depth) saved}}
  {spatial : ParameterPath.SpatialRefinement path (common - path.sampling.depth)}
  {points : OuterSubdivision.NewOuterPoints polygon indexed.val spatial}
  {words : FineWords path common spatial fine fineExteriors}

/-- Read the retained inner word and filling data. -/
@[expose] def inner
    (tail : FillingTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
      interior saved indexed spatial points words) : InnerData polygon collar :=
  tail.1

/-- Read the retained cyclic outer refinement row mesh. -/
@[expose] def rows
    (tail : FillingTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
      interior saved indexed spatial points words) :
    CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior.val :=
  tail.2.1

/-- Read the retained sewn row patch cut. -/
@[expose] def cut
    (tail : FillingTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
      interior saved indexed spatial points words) :
    {actual : SewnPatch tail.rows.mesh.faces // actual = tail.rows.sewRows.val} :=
  tail.2.2.1

/-- Read the retained closing radial boundary split pair. -/
@[expose] def pair
    (tail : FillingTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
      interior saved indexed spatial points words) :
    {actual :
      (first : {split : BoundarySplit tail.cut.val.boundary // split.edge =
        CyclicOuterRefinement.sourceRadial interior.val
          ⟨0, polygon.joinedReadings_pos.trans_eq collar.count_eq.symm⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior.val
            ⟨0, polygon.joinedReadings_pos.trans_eq collar.count_eq.symm⟩).reverse} //
        actual = tail.rows.closingPair tail.cut.val tail.cut.property} :=
  tail.2.2.2.1

/-- Read the retained edge cancellation closing the sewn row boundary. -/
@[expose] def cancelled
    (tail : FillingTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
      interior saved indexed spatial points words) :
    {actual : EdgeCancellation tail.cut.val.boundary //
      actual = tail.rows.closingCancellation
        ((Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm)
        tail.cut.val tail.cut.property tail.pair.val tail.pair.property} :=
  tail.2.2.2.2.1

/-- Read the same closure suffix after the five supplied filling fields. -/
@[expose] def closureTail
    (tail : FillingTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
      interior saved indexed spatial points words) :
    ClosureTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
      interior saved indexed spatial points words tail.inner tail.rows tail.cut tail.pair tail.cancelled :=
  tail.2.2.2.2.2

end FillingTail

section

variable {budget : Fraction.Rational}
  (path : ParameterPath overlaps budget) (polygon : Polygon path) {directions : polygon.CornerDirections}
  (collar : Collar polygon directions)

/-- The original five subdivision fields followed by their same retained filling tail.

The saved entries, original index, spatial cache, points and fine words
keep their actual owners. This exact view performs no subdivision,
point preparation or word construction.
-/
@[expose] def SubdivisionTail
    (common : Nat) (fine : CellMeshes.Refinement cells (cells.depth + common))
    (fineExteriors : CellMeshes.Refinement.Exteriors fine)
    (fineVertices : CellMeshes.Refinement.VertexBank fine)
    {fineSewing : fineExteriors.Sewing} (fineIdentified : fineSewing.Vertices fineVertices)
    (blockCount : Nat) (blockSizes : Nat → Nat) (blockTotal : Nat)
    (blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes) (block : Fin blockCount)
    (blockSize_eq : collar.count = blockSizes block.val)
    (interior : {value : Nat // value + 1 = 2 ^ (common - path.sampling.depth)}) : Type 2 :=
  (saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}) ×
  (indexed : {actual : OuterSubdivision polygon (common - path.sampling.depth) saved //
    actual = prepareOuterSubdivision polygon (common - path.sampling.depth) saved}) ×
  ((spatial : ParameterPath.SpatialRefinement path (common - path.sampling.depth)) ×
  (points : OuterSubdivision.NewOuterPoints polygon indexed.val spatial) ×
  (words : FineWords path common spatial fine fineExteriors) ×
  FillingTail path polygon collar common fine fineExteriors fineVertices fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
    interior saved indexed spatial points words)

end

namespace SubdivisionTail

variable {budget : Fraction.Rational}
  {path : ParameterPath overlaps budget} {polygon : Polygon path} {directions : polygon.CornerDirections}
  {collar : Collar polygon directions}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}
  {fineSewing : fineExteriors.Sewing} {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}
  {interior : {value : Nat // value + 1 = 2 ^ (common - path.sampling.depth)}}

/-- Read the retained reversed outer subdivision entries. -/
@[expose] def saved
    (tail : SubdivisionTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq interior) :
    {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse} :=
  tail.1

/-- Read the retained indexed outer subdivision table. -/
@[expose] def indexed
    (tail : SubdivisionTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq interior) :
    {actual : OuterSubdivision polygon (common - path.sampling.depth) tail.saved //
      actual = prepareOuterSubdivision polygon (common - path.sampling.depth) tail.saved} :=
  tail.2.1

/-- Read the retained spatial refinement of the parameter path. -/
@[expose] def spatial
    (tail : SubdivisionTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq interior) :
    ParameterPath.SpatialRefinement path (common - path.sampling.depth) :=
  tail.2.2.1

/-- Read the retained new outer points cache. -/
@[expose] def points
    (tail : SubdivisionTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq interior) :
    OuterSubdivision.NewOuterPoints polygon tail.indexed.val tail.spatial :=
  tail.2.2.2.1

/-- Read the retained fine ordinary host words bank. -/
@[expose] def words
    (tail : SubdivisionTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq interior) :
    FineWords path common tail.spatial fine fineExteriors :=
  tail.2.2.2.2.1

/-- Read the same filling suffix after the five supplied subdivision fields. -/
@[expose] def fillingTail
    (tail : SubdivisionTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq interior) :
    FillingTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq
      interior tail.saved tail.indexed tail.spatial tail.points tail.words :=
  tail.2.2.2.2.2

end SubdivisionTail

namespace PreparedCapAt

section

variable {budget : Fraction.Rational}
  (path : ParameterPath overlaps budget) (polygon : Polygon path) {directions : polygon.CornerDirections}
  (collar : Collar polygon directions)

/-- The complete retained cap-cache type on its actual original path, polygon and collar.

Every original dependent field, count, equality and bounded index is
retained in its existing tuple position. The named type specializes only
these supplied original owners, without copying data or changing the
endpoint, refinement, filling, label or indexed result objects.
-/
@[expose] def Stages
    (common : Nat) (fine : CellMeshes.Refinement cells (cells.depth + common))
    (fineExteriors : CellMeshes.Refinement.Exteriors fine)
    (fineVertices : CellMeshes.Refinement.VertexBank fine)
    {fineSewing : fineExteriors.Sewing} (fineIdentified : fineSewing.Vertices fineVertices)
    (blockCount : Nat) (blockSizes : Nat → Nat) (blockTotal : Nat)
    (blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes) (block : Fin blockCount)
    (blockSize_eq : collar.count = blockSizes block.val) : Type 3 :=
  (bank : {actual : EndpointBank polygon // actual = EndpointBank.ofPolygon polygon collar.count collar.count_eq}) ×
  (_oldPoints : Collar.VertexPoints polygon collar bank.val) ×
  ((interior : {value : Nat // value + 1 = 2 ^ (common - path.sampling.depth)}) ×
  SubdivisionTail path polygon collar common fine fineExteriors fineVertices fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq interior)

end

namespace Stages

variable {budget : Fraction.Rational}
  {path : ParameterPath overlaps budget} {polygon : Polygon path} {directions : polygon.CornerDirections}
  {collar : Collar polygon directions}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}
  {fineSewing : fineExteriors.Sewing} {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}

/-- Read the retained endpoint bank of the polygon. -/
@[expose] def bank
    (stages : Stages path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    {actual : EndpointBank polygon // actual = EndpointBank.ofPolygon polygon collar.count collar.count_eq} :=
  stages.1

/-- Read the retained original collar vertex-point cache. -/
@[expose] def oldPoints
    (stages : Stages path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    Collar.VertexPoints polygon collar stages.bank.val :=
  stages.2.1

/-- Read the retained count of introduced outer interior vertices with its dyadic power law. -/
@[expose] def interior
    (stages : Stages path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    {value : Nat // value + 1 = 2 ^ (common - path.sampling.depth)} :=
  stages.2.2.1

/-- Read the retained subdivision suffix after the endpoint bank, old points and interior count. -/
@[expose] def subdivisionTail
    (stages : Stages path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    SubdivisionTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq stages.interior :=
  stages.2.2.2

end Stages

end PreparedCapAt

section

variable {budget : Fraction.Rational}
  (path : ParameterPath overlaps budget) (polygon : Polygon path) {directions : polygon.CornerDirections}
  (collar : Collar polygon directions)

set_option genInjectivity false in
/-- A cap realization retaining its original complete preparation stages.

The source path, polygon and collar own the caches. The finer ordinary
mesh and exact global inner block remain indices of the same endpoint,
subdivision, filling, closure, label and mapped face values.
-/
structure PreparedCapAt
    (common : Nat) (fine : CellMeshes.Refinement cells (cells.depth + common))
    (fineExteriors : CellMeshes.Refinement.Exteriors fine)
    (fineVertices : CellMeshes.Refinement.VertexBank fine)
    {fineSewing : fineExteriors.Sewing} (fineIdentified : fineSewing.Vertices fineVertices)
    (blockCount : Nat) (blockSizes : Nat → Nat) (blockTotal : Nat)
    (blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes) (block : Fin blockCount)
    (blockSize_eq : collar.count = blockSizes block.val) : Type 3 where
  /-- The same ordered stage values and their original defining receipts. -/
  stages : PreparedCapAt.Stages path polygon collar common fine fineExteriors fineVertices fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq

end

constructive_injectivity PreparedCapAt

namespace PreparedCapAt

variable {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : Polygon path} {directions : polygon.CornerDirections} {collar : Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}

/-- Read the same original endpoint bank from the supplied path-indexed cap caches. -/
@[expose] def endpointBank
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) : EndpointBank polygon :=
  prepared.stages.bank.val

/-- Read the same original vertex-point cache at the same supplied endpoint bank. -/
@[expose] def vertexPoints
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    Collar.VertexPoints polygon collar prepared.endpointBank := prepared.stages.oldPoints

/-- Read the actual retained number of introduced outer vertices on each original row. -/
@[expose] def interior
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) : Nat :=
  prepared.stages.interior.val

/-- Read the same subdivision suffix after the original bank, points and interior receipt. -/
@[expose] def subdivisionTail
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    SubdivisionTail path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq prepared.stages.interior :=
  prepared.stages.subdivisionTail

/-- Read the same original mapped triangle list without materializing another face bank. -/
@[expose] def triangles
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    List (Stokes.OrientedTriangle (fineVertices.count + blockTotal)) :=
  LabelledResult.triangles (ClosureTail.labelledResult (FillingTail.closureTail
    (SubdivisionTail.fillingTail (subdivisionTail prepared))))

/-- Read the same original Indexed realization of the saved triangle list. -/
@[expose] def indexed
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    BoundaryCaps.Indexed prepared.triangles :=
  LabelledResult.indexed (ClosureTail.labelledResult (FillingTail.closureTail
    (SubdivisionTail.fillingTail (subdivisionTail prepared))))

/-- The saved triangle list has the original checked annular and inner-filling face count.

The right side reads the retained inner-row size. A family consumer can
materialize its face-count table once before computing the face total;
this law does not claim that its numerical sum is another stored field.
-/
theorem triangles_length
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    prepared.triangles.length =
      Fin.Family.total collar.count (fun _ => prepared.interior + 2) +
        (collar.count - 3 + 1) :=
  LabelledResult.triangles_length (ClosureTail.labelledResult (FillingTail.closureTail
    (SubdivisionTail.fillingTail (subdivisionTail prepared))))

end PreparedCapAt

/-- Complete actual caches of one saved collar at the shared ordinary depth and global inner block.

Every field is an existing original object, vector or certified tuple.
The original path, polygon, directions and collar remain those retained
by G. The final Indexed result shares the supplied actual closure face
bank, and both old vertex-point banks remain available for global images.
-/
@[expose] def PreparedCap (G : SeparatedBalancedPreparation cycle overlaps requested)
    (common : Nat) (fine : CellMeshes.Refinement cells (cells.depth + common))
    (fineExteriors : CellMeshes.Refinement.Exteriors fine)
    (fineVertices : CellMeshes.Refinement.VertexBank fine)
    {fineSewing : fineExteriors.Sewing} (fineIdentified : fineSewing.Vertices fineVertices)
    (blockCount : Nat) (blockSizes : Nat → Nat) (blockTotal : Nat)
    (blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes) (block : Fin blockCount)
    (blockSize_eq : G.collar.count = blockSizes block.val) : Type 3 :=
  PreparedCapAt G.retainedPath G.polygon G.collar
    common fine fineExteriors fineVertices fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
