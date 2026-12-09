module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Labels
import Purelib.Data.Fin.Family.Prefix
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.VertexIncidence.HostEndpoint
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Sewing
import Purelib.Data.Fin
import Purelib.Topology.Surface.Sewing.VertexSewing

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-! # Original vertex labels of a retained branch cap -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational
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

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Data.Fin (addCases addCases_left addCases_right addCases_split)
open Purelib.Geometry.Rational.Polygon.Collar
open ParameterPath.SpatialRefinement (FineWords)
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

namespace Collar.SeparatedBalancedPreparation

open LiftedMeshes.VertexPreparation.Collars (LabelRow)

namespace PreparedCapAt

/-- Transport a signed endpoint reading of the same retained boundary edge. -/
private theorem incident_of_endpoint {width : Nat} {word : List (Stokes.OrientedEdge width)}
    {value ambient : Fin width} {finish : Bool}
    (incidence : ∃ edge, edge ∈ word ∧ (if finish then edge.finish else edge.start) = value)
    (same : value = ambient) :
    ∃ edge, edge ∈ word ∧ (edge.start = ambient ∨ edge.finish = ambient) := by
  obtain ⟨edge, member, read⟩ := incidence
  refine ⟨edge, member, ?_⟩
  cases finish
  · exact Or.inl (read.trans same)
  · exact Or.inr (read.trans same)

/-- The retained lift can output a shared coordinate only from that same local shared coordinate. -/
private theorem shared_input_of_label {shared count : Nat} {sizes : Nat → Nat}
    {total : Nat} {total_eq : total = Fin.Family.total count sizes}
    {block : Fin count} {localCount : Nat} {local_eq : localCount = sizes block.val}
    {length : Nat} {labels : Data.Vector (Fin (shared + localCount)) length}
    (row : LabelRow shared count sizes total total_eq block localCount local_eq length labels)
    (vertex : Fin (shared + localCount)) (ambient : Fin shared)
    (same : row.1.val vertex = Fin.castAdd total ambient) :
    vertex = Fin.castAdd localCount ambient := by
  let castLocal := Fin.cast (congrArg (Nat.add shared) local_eq)
  have lifted : Fin.Family.lift shared count sizes block (castLocal vertex) =
      Fin.Family.lift shared count sizes block (castLocal (Fin.castAdd localCount ambient)) :=
    Fin.ext (congrArg (fun value : Fin (shared + total) => value.val) ((row.1.property vertex).symm.trans
      (same.trans ((LabelRow.lift_shared row ambient).symm.trans (row.1.property _)))))
  have inputs := Fin.Family.lift_injective shared count sizes block lifted
  exact Fin.ext (congrArg (fun value : Fin (shared + sizes block.val) => value.val) inputs)

variable {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
  {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square} {budget : Fraction.Rational}
  {path : ParameterPath overlaps budget} {polygon : Polygon path} {directions : polygon.CornerDirections}
  {collar : Collar polygon directions} {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat}
  {blockSizes : Nat → Nat} {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes}
  {block : Fin blockCount} {blockSize_eq : collar.count = blockSizes block.val}

/-- A shared cap label already occurs on the original fine hole boundary.

The three original local label cases are the old outer row, the retained
inner row, and a new outer child. The stored global lift separates the
inner row from the shared prefix. Both outer cases read an exact saved
fine host endpoint.
-/
theorem shared_vertex_on_holeBoundary
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole)
    (vertex : Fin (refinedVertexCount collar.count cap.interior))
    (ambient : Fin fineVertices.count)
    (same : cap.labels vertex = Fin.castAdd blockTotal ambient) :
    ∃ edge, edge ∈ fineBoundary.indexedEdges fineIdentified ∧
      (edge.start = ambient ∨ edge.finish = ambient) := by
  let outer := cap.subdivisionTail
  let result := outer.fillingTail.closureTail.labelledResult
  let localLabels := result.1
  let words := outer.words
  have sharedRead : result.2.1.1.val (localLabels.val vertex) = Fin.castAdd blockTotal ambient :=
    (cap.label_apply vertex).symm.trans same
  have localRead := shared_input_of_label result.2.1 (localLabels.val vertex) ambient sharedRead
  rcases addCases_split (leftSize := 2 * collar.count) (rightSize := cap.interior * collar.count) vertex with
    ⟨old, old_eq⟩ | ⟨code, code_eq⟩
  · rcases addCases_split (leftSize := collar.count) (rightSize := collar.count)
      (Fin.cast (Nat.two_mul collar.count) old) with ⟨index, index_eq⟩ | ⟨index, index_eq⟩
    · have oldRead : old = outerIndex index :=
        Fin.ext (congrArg (fun value : Fin (collar.count + collar.count) => value.val) index_eq)
      have vertexRead : vertex = retainVertex cap.interior (outerIndex index) :=
        old_eq.trans (congrArg (Fin.castAdd (cap.interior * collar.count)) oldRead)
      let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
        (cap.interior + 1) cap.stages.interior.property outer.indexed.val outer.indexed.property
        (Code.encode index ⟨0, Nat.succ_pos cap.interior⟩)
      let retained := retainVertex cap.interior (outerIndex index)
      have outerRead := (congrArg (fun actual => actual retained) localLabels.property).trans
        (OuterSubdivision.NewOuterPoints.commonLabels_outer polygon collar.count collar.count_eq
          cap.interior cap.stages.interior.property outer.indexed.val outer.indexed.property
          outer.spatial outer.points words fineIdentified index)
      have endpoint : entry.commonEndpoint outer.spatial words fineIdentified false = ambient :=
        Fin.ext (congrArg (fun value : Fin (fineVertices.count + collar.count) => value.val)
          (outerRead.symm.trans ((congrArg localLabels.val vertexRead).symm.trans localRead)))
      exact incident_of_endpoint (cap.hostEndpoint_on_holeBoundary fineBoundary entry false) endpoint
    · have oldRead : old = innerIndex index :=
        Fin.ext (congrArg (fun value : Fin (collar.count + collar.count) => value.val) index_eq)
      have vertexRead : vertex = retainVertex cap.interior (innerIndex index) :=
        old_eq.trans (congrArg (Fin.castAdd (cap.interior * collar.count)) oldRead)
      let retained := retainVertex cap.interior (innerIndex index)
      have innerRead := (congrArg (fun actual => actual retained) localLabels.property).trans
        (OuterSubdivision.NewOuterPoints.commonLabels_inner polygon collar.count collar.count_eq
          cap.interior cap.stages.interior.property outer.indexed.val outer.indexed.property
          outer.spatial outer.points words fineIdentified index)
      have values : fineVertices.count + index.val = ambient.val :=
        congrArg Fin.val (innerRead.symm.trans ((congrArg localLabels.val vertexRead).symm.trans localRead))
      exact (Nat.not_le_of_gt ambient.isLt ((Nat.le_add_right _ _).trans_eq values)).elim
  · let entry := (OuterSubdivision.pointAtCode polygon collar.count collar.count_eq cap.interior
      cap.stages.interior.property outer.indexed.val outer.indexed.property outer.spatial outer.points code).1
    have codeRead := (congrArg (fun actual => actual (Fin.natAdd (2 * collar.count) code)) localLabels.property).trans
      (OuterSubdivision.NewOuterPoints.commonLabels_code polygon collar.count collar.count_eq
        cap.interior cap.stages.interior.property outer.indexed.val outer.indexed.property
        outer.spatial outer.points words fineIdentified code)
    have endpoint : entry.commonEndpoint outer.spatial words fineIdentified true = ambient :=
      Fin.ext (congrArg (fun value : Fin (fineVertices.count + collar.count) => value.val)
        (codeRead.symm.trans ((congrArg localLabels.val code_eq).symm.trans localRead)))
    exact incident_of_endpoint (cap.hostEndpoint_on_holeBoundary fineBoundary entry true) endpoint

/-- Every original ambient label seen in an actual cap face occurs on the finer hole boundary.

The proof reads the same mapped face at the supplied index and corner,
then identifies that shared label in the original directed fine edge word.
-/
theorem shared_face_corner_on_holeBoundary
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole)
    (face : Fin cap.triangles.length) (side : Fin 3)
    (ambient : Fin fineVertices.count)
    (same : ((cap.indexed.triangulation.faces face).edge side).start = Fin.castAdd blockTotal ambient) :
    ∃ edge, edge ∈ fineBoundary.indexedEdges fineIdentified ∧
      (edge.start = ambient ∨ edge.finish = ambient) := by
  let original := cap.sourceFace face
  let vertex := (original.edge side).start
  have read := (cap.indexed.triangulation_faces face).trans (cap.indexed_face face)
  have starts : ((VertexSewing.OrientedTriangle.map cap.labels original).edge side).start = cap.labels vertex := by
    dsimp only [vertex]
    unfold Stokes.OrientedTriangle.edge VertexSewing.OrientedTriangle.map
    split
    · rfl
    · split <;> rfl
  have point := congrArg (fun triangle => (triangle.edge side).start) read
  exact cap.shared_vertex_on_holeBoundary fineBoundary vertex ambient
    (starts.symm.trans (point.symm.trans same))

end PreparedCapAt

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
