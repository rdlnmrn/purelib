module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Labels
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Fin.Family
import Purelib.Data.Fin.Product.Code
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Labels

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-!
# Original vertices of the annular cap triangles

The front fan and unchanged second triangle keep their original signed
endpoints and the saved cap label map.
-/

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

/-- The three global labels of every actual annular fan are its saved right endpoint, left endpoint and inner anchor. -/
theorem fan_vertices
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (retains : CellMeshes.Refinement.Retains refined fine) (embedded : polygon.Embedded)
    (index : Fin collar.count) (fan : Fin (cap.interior + 1)) :
    let outer := cap.subdivisionTail
    let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      outer.indexed.val outer.indexed.property (Code.encode index fan.rev)
    VertexSewing.OrientedTriangle.map cap.labels
      (outer.fillingTail.rows.mesh.faces
        (Fin.Family.encode collar.count (fun _ => cap.interior + 2) ⟨index, fan.castSucc⟩)) =
      ⟨cap.labelLift (Fin.castAdd collar.count
          (entry.commonEndpoint outer.spatial outer.words fineIdentified true)),
        cap.labelLift (Fin.castAdd collar.count
          (entry.commonEndpoint outer.spatial outer.words fineIdentified false)),
        cap.labelLift (Fin.natAdd fineVertices.count index)⟩ := by
  let outer := cap.subdivisionTail
  let rows := outer.fillingTail.rows
  let native : Fin (cap.interior + 1) := ⟨cap.interior - fan.val, by have bound := fan.isLt; omega0⟩
  let entryAt := fun child : Fin (cap.interior + 1) => OuterSubdivision.entryAtCode polygon
    collar.count collar.count_eq (cap.interior + 1) cap.stages.interior.property
    outer.indexed.val outer.indexed.property (Code.encode index child)
  let face := rows.mesh.faces
    (Fin.Family.encode collar.count (fun _ => cap.interior + 2) ⟨index, fan.castSucc⟩)
  have edgeRead := CyclicOuterRefinement.mesh_outer_edge rows index fan
  have endpoints := cap.native_labels retains embedded index native
  have right := (congrArg (fun edge => cap.labels edge.start) edgeRead).trans endpoints.2
  have left := (congrArg (fun edge => cap.labels edge.finish) edgeRead).trans endpoints.1
  have faceRead := (rows.mesh_encoded_face index fan.castSucc).trans
    (CyclicOuterRefinement.row_face_read (rows.row index) fan.castSucc)
  have front : fan.castSucc.val < cap.interior + 1 := fan.isLt
  have thirdRead : face.third = retainVertex cap.interior (innerIndex index) :=
    congrArg Stokes.OrientedTriangle.third (faceRead.trans (dite_eq_left front))
  have third := (congrArg cap.labels thirdRead).trans (cap.inner_label index)
  have reversed : native = fan.rev := by
    apply Fin.ext
    change cap.interior - fan.val = cap.interior + 1 - (fan.val + 1)
    have bound := fan.isLt
    omega0
  have entryRead := congrArg entryAt reversed
  have rightRead := right.trans (congrArg
    (fun entry => cap.labelLift (Fin.castAdd collar.count
      (entry.commonEndpoint outer.spatial outer.words fineIdentified true))) entryRead)
  have leftRead := left.trans (congrArg
    (fun entry => cap.labelLift (Fin.castAdd collar.count
      (entry.commonEndpoint outer.spatial outer.words fineIdentified false))) entryRead)
  exact (congrArg₂ (fun first second => (⟨first, second, cap.labels face.third⟩ :
      Stokes.OrientedTriangle (fineVertices.count + blockTotal))) rightRead leftRead).trans
    (congrArg (fun last => (⟨_, _, last⟩ : Stokes.OrientedTriangle (fineVertices.count + blockTotal))) third)

/-- The unchanged second row triangle retains its final outer endpoint and both original inner corners. -/
theorem second_vertices
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (retains : CellMeshes.Refinement.Retains refined fine) (embedded : polygon.Embedded)
    (index : Fin collar.count) :
    let outer := cap.subdivisionTail
    let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
    let next := Successor.cyclicSuccessor positive index
    let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
      (cap.interior + 1) cap.stages.interior.property outer.indexed.val outer.indexed.property
      (Code.encode index (Fin.last cap.interior))
    VertexSewing.OrientedTriangle.map cap.labels
      (outer.fillingTail.rows.mesh.faces (Fin.Family.encode collar.count
        (fun _ => cap.interior + 2) ⟨index, Fin.last (cap.interior + 1)⟩)) =
      ⟨cap.labelLift (Fin.castAdd collar.count
          (entry.commonEndpoint outer.spatial outer.words fineIdentified true)),
        cap.labelLift (Fin.natAdd fineVertices.count index),
        cap.labelLift (Fin.natAdd fineVertices.count next)⟩ := by
  let outer := cap.subdivisionTail
  let rows := outer.fillingTail.rows
  let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  let next := Successor.cyclicSuccessor positive index
  let native := Fin.last cap.interior
  have endpoints := cap.native_labels retains embedded index native
  have final : native.val = cap.interior := rfl
  have selected : (if ended : native.val = cap.interior then
        retainVertex cap.interior (outerIndex next)
      else outerMiddle index ⟨native.val, by have bound := native.isLt; omega0⟩) =
        retainVertex cap.interior (outerIndex next) := dite_eq_left final
  have outerRead := (congrArg cap.labels selected).symm.trans endpoints.2
  have faceRead := (rows.mesh_encoded_face index (Fin.last (cap.interior + 1))).trans
    (CyclicOuterRefinement.row_face_read (rows.row index) (Fin.last (cap.interior + 1)))
  have notFront : ¬(Fin.last (cap.interior + 1)).val < cap.interior + 1 := Nat.lt_irrefl _
  have lastRead := faceRead.trans (dite_eq_right notFront)
  apply (congrArg (VertexSewing.OrientedTriangle.map cap.labels) lastRead).trans
  exact (congrArg₂ (fun first second => (⟨first, second,
      cap.labels (retainVertex cap.interior (innerIndex next))⟩ :
        Stokes.OrientedTriangle (fineVertices.count + blockTotal))) outerRead (cap.inner_label index)).trans
    (congrArg (fun last => (⟨_, _, last⟩ : Stokes.OrientedTriangle (fineVertices.count + blockTotal)))
      (cap.inner_label next))

end PreparedCapAt

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
