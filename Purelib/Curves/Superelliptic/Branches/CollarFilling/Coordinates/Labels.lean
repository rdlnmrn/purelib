module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Labels
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Fin.Family
import Purelib.Data.Fin.Product.Code
import Purelib.Riemann.Branches.ClearSheetContinuation

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-!
# Retained vertex labels of the original cap

The mapped labels read the same local inner and native endpoint labels.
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

/-- Read the same actual retained global lift beside the saved final label vector. -/
@[expose] def labelLift
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    Fin (fineVertices.count + collar.count) → Fin (fineVertices.count + blockTotal) :=
  cap.subdivisionTail.fillingTail.closureTail.labelledResult.2.1.1.val

/-- The same stored global label vector applies its same retained lift to each original local label. -/
theorem label_apply
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (vertex : Fin (refinedVertexCount collar.count cap.interior)) :
    cap.labels vertex = cap.labelLift
      (cap.subdivisionTail.fillingTail.closureTail.labelledResult.1.val vertex) := by
  let result := cap.subdivisionTail.fillingTail.closureTail.labelledResult
  exact (LabelRow.apply_eq fineVertices.count blockCount blockSizes blockTotal blockTotal_eq block
    collar.count blockSize_eq (refinedVertexCount collar.count cap.interior)
    result.1.val result.2.1 vertex).trans (result.2.1.1.property (result.1.val vertex)).symm

/-- Every unchanged inner vertex has its same original appended label under the retained global lift. -/
theorem inner_label
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) (index : Fin collar.count) :
    cap.labels (retainVertex cap.interior (innerIndex index)) =
      cap.labelLift (Fin.natAdd fineVertices.count index) := by
  let outer := cap.subdivisionTail
  let localLabels := outer.fillingTail.closureTail.labelledResult.1
  let vertex := retainVertex cap.interior (innerIndex index)
  have localRead := (congrArg (fun actual => actual vertex) localLabels.property).trans
    (OuterSubdivision.NewOuterPoints.commonLabels_inner polygon collar.count collar.count_eq
      cap.interior cap.stages.interior.property outer.indexed.val outer.indexed.property outer.spatial
      outer.points outer.words fineIdentified index)
  exact (cap.label_apply vertex).trans (congrArg cap.labelLift localRead)

/-- Both actual native endpoint labels use the same saved host endpoints under the retained global lift. -/
theorem native_labels
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (retains : CellMeshes.Refinement.Retains refined fine) (embedded : polygon.Embedded)
    (index : Fin collar.count) (native : Fin (cap.interior + 1)) :
    let outer := cap.subdivisionTail
    let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      outer.indexed.val outer.indexed.property (Code.encode index native)
    (cap.labels (if zero : native.val = 0 then retainVertex cap.interior (outerIndex index)
      else outerMiddle index ⟨native.val - 1, by have bound := native.isLt; omega0⟩) =
      cap.labelLift (Fin.castAdd collar.count
        (entry.commonEndpoint outer.spatial outer.words fineIdentified false))) ∧
    (cap.labels (if final : native.val = cap.interior then retainVertex cap.interior
        (outerIndex (Successor.cyclicSuccessor
          (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) index))
      else outerMiddle index ⟨native.val, by have bound := native.isLt; omega0⟩) =
      cap.labelLift (Fin.castAdd collar.count
        (entry.commonEndpoint outer.spatial outer.words fineIdentified true))) := by
  let outer := cap.subdivisionTail
  let labelled := outer.fillingTail.closureTail.labelledResult
  let localLabels := labelled.1
  let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
    (cap.interior + 1) cap.stages.interior.property outer.indexed.val outer.indexed.property (Code.encode index native)
  let first := if zero : native.val = 0 then retainVertex cap.interior (outerIndex index)
    else outerMiddle index ⟨native.val - 1, by have bound := native.isLt; omega0⟩
  let last := if final : native.val = cap.interior then retainVertex cap.interior
      (outerIndex (Successor.cyclicSuccessor
        (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) index))
    else outerMiddle index ⟨native.val, by have bound := native.isLt; omega0⟩
  have localRead := OuterSubdivision.NewOuterPoints.commonLabels_native polygon collar.count collar.count_eq
    cap.interior cap.stages.interior.property outer.indexed.val outer.indexed.property outer.spatial
    outer.points outer.words fineIdentified retains embedded
    (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) localLabels.val localLabels.property index native
  exact ⟨(cap.label_apply first).trans (congrArg cap.labelLift localRead.1),
    (cap.label_apply last).trans (congrArg cap.labelLift localRead.2)⟩

end PreparedCapAt

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
