module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Origin.Transport
public import Purelib.Topology.Polygon.Stokes.Attachment.InnerRefinement
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Sewing
import Purelib.Topology.Mesh.EdgeCancellation

/-! # The native original branch cap with its refined inner ear -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface
open Purelib.Geometry.Rational.Polygon.Ear.Filling
open Framed (ChartDomains)
open PuncturedFaces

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

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable {cycle : lifted.Cycle base} {start : Nat}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {requested : Fraction.Rational} {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

namespace PreparedCapAt

variable {blockSize_eq : collar.count = blockSizes block.val}

set_option cleanup.letToHave false in
/-- The reattached cap keeps the exact original exterior and both native face blocks. -/
@[expose] public def NativeOriginCap
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (inserted : Certificate.InsertionResult cap.subdivisionTail.fillingTail.inner.2.val.1.val) : Type :=
  let filling := cap.subdivisionTail.fillingTail
  Stokes.Triangulation.AttachedInnerRefinement filling.rows.mesh (cap.nativeInsertedInner inserted)
    filling.closureTail.outerEdges.val

set_option cleanup.letToHave false in
/-- Replace the inner ear in the original native cap using its retained annular rows and words.

The original closing cut and cancellation supply the annular boundary
order. The inserted ear retains the exact opposite inner word. The
existing attachment closes the same ordered seam and keeps every
annular triangle at its old position.
-/
public def prepareNativeOriginCap
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (inserted : Certificate.InsertionResult cap.subdivisionTail.fillingTail.inner.2.val.1.val) :
    cap.NativeOriginCap inserted := by
  let filling := cap.subdivisionTail.fillingTail
  let closure := filling.closureTail
  let rows := filling.rows
  let cut := filling.cut
  let pair := filling.pair
  let cancelled := filling.cancelled
  let outer := closure.outerEdges
  let inner := closure.innerEdges
  have large := (Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm
  have original := rows.boundary_order large cut.val cut.property pair.val pair.property
    cancelled.val cancelled.property
  have signed : cancelled.val.boundary = outer.val ++ inner.val :=
    ((congrArg EdgeCancellation.boundary cancelled.property).trans
      (rows.closingCancellation_boundary large cut.val cut.property pair.val pair.property)).trans
      (congrArg₂ List.append outer.property inner.property).symm
  have order := Eq.mp (congrArg (Stokes.EdgeReordering rows.mesh.boundary) signed) original
  have reduced := List.Pairwise.sublist (List.sublist_append_left outer.val inner.val)
    (Eq.mp (congrArg (fun word => word.Pairwise (fun first last => first ≠ last.reverse)) signed)
      cancelled.val.noReversePair)
  exact Stokes.Triangulation.attachInnerRefinement rows.mesh (cap.nativeInsertedInner inserted) outer.val inner.val
    order (cap.nativeInsertedInner_boundary inserted) reduced

end PreparedCapAt

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
