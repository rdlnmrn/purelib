module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.InnerContact
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.Inner
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Contact

/-! # Cancellation of opposite original contacts within the inner filling -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Primitive.Certificate (DensePrimitive)
open Purelib.RootIsolation
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable
    {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {square : Purelib.Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

namespace FaceQuery

namespace CornerBank

set_option cleanup.letToHave false in
/-- The original inner contact reverses endpoints in the saved queries. -/
public theorem innerContact_samples_reverse (bank : CornerBank G cap)
    (native : SourceContact cap.subdivisionTail.fillingTail.inner.2.val.1.val.faces) (stage : Nat) :
    let contact := PreparedCapAt.embedInnerContact G cap native
    let read (face : Fin cap.triangles.length) (corner : Fin 3) :=
      chartParameter G cap (queries G cap bank face corner) stage
    read contact.right.source contact.right.first = read contact.left.source contact.left.last ∧
      read contact.right.source contact.right.last = read contact.left.source contact.left.first := by
  have face := InnerFilling.facePoint_contact
    G.polygon G.collar cap.subdivisionTail.fillingTail.inner.2 native
  have rightFirst := chartParameter_inner G cap bank native.right.source native.right.first stage
  have rightLast := chartParameter_inner G cap bank native.right.source native.right.last stage
  have leftFirst := chartParameter_inner G cap bank native.left.source native.left.first stage
  have leftLast := chartParameter_inner G cap bank native.left.source native.left.last stage
  exact ⟨rightFirst.trans (face.1.trans leftLast.symm), rightLast.trans (face.2.trans leftFirst.symm)⟩

set_option cleanup.letToHave false in
/-- Both signed increments of the same inner filling contact cancel in the retained primitive table. -/
public theorem innerContact_cancel {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {stage : Nat}
    {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (bank : CornerBank G cap) (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (native : SourceContact cap.subdivisionTail.fillingTail.inner.2.val.1.val.faces) (sampleStage : Nat) :
    let contact := PreparedCapAt.embedInnerContact G cap native
    let values := cornerValuesAt G cap primitive (queries G cap bank) sampleStage
    contact.left.increment values + contact.right.increment values = 0 := by
  let contact := PreparedCapAt.embedInnerContact G cap native
  have same := innerContact_samples_reverse G cap bank native sampleStage
  exact contact_cancel_at G cap (model := model) primitive (queries G cap bank)
    sampleStage contact same.1 same.2

end CornerBank
end FaceQuery
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
