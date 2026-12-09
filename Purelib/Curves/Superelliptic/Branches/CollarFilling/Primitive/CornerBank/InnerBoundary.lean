module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.InnerBoundary
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.Inner
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.AnnularInnerBoundary
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Boundary.Endpoints

/-! # Cancellation along the native boundary of the inner cap filling -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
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
/-- The two sides of a native inner boundary contact read reversed endpoints at the common stage. -/
public theorem innerBoundary_samples_reverse (bank : CornerBank G cap)
    (index : Fin G.polygon.joinedReadings.length)
    (owner : cap.InnerBoundarySource index) (stage : Nat) :
    let contact := PreparedCapAt.innerBoundaryContact G cap index owner
    let read (face : Fin cap.triangles.length) (corner : Fin 3) :=
      chartParameter G cap (queries G cap bank face corner) stage
    read contact.right.source contact.right.first = read contact.left.source contact.left.last ∧
      read contact.right.source contact.right.last = read contact.left.source contact.left.first := by
  let row := Fin.cast G.collar.count_eq.symm index
  let edgePoint (time : Fraction.Rational) : Canonical :=
    InnerFilling.edgePoint G.polygon G.collar
      cap.subdivisionTail.fillingTail.inner.2 owner.face owner.2.val.first time
  have zero : 1 - (1 : Fraction.Rational) = 0 := by decide
  have one : 1 - (0 : Fraction.Rational) = 1 := by decide
  have face := InnerFilling.BoundaryPreparation.facePoint_endpoints owner
  have innerFirst := chartParameter_inner G cap bank owner.face owner.2.val.first stage
  have innerLast := chartParameter_inner G cap bank owner.face owner.2.val.last stage
  have annular := annular_innerBoundary_samples G cap bank row owner stage
  exact ⟨innerFirst.trans (face.1.trans ((congrArg edgePoint zero).symm.trans annular.2.symm)),
    innerLast.trans (face.2.trans ((congrArg edgePoint one).symm.trans annular.1.symm))⟩

set_option cleanup.letToHave false in
/-- The annular inner side cancels with its original oppositely directed filling side.

Both increments are evaluated in the supplied corner table using the same
retained branch primitive and observation stage.
-/
public theorem innerBoundaryContact_cancel {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {stage : Nat}
    {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (bank : CornerBank G cap) (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (index : Fin G.polygon.joinedReadings.length)
    (owner : cap.InnerBoundarySource index) (sampleStage : Nat) :
    let contact := PreparedCapAt.innerBoundaryContact G cap index owner
    let values := cornerValuesAt G cap primitive (queries G cap bank) sampleStage
    contact.left.increment values + contact.right.increment values = 0 := by
  let contact := PreparedCapAt.innerBoundaryContact G cap index owner
  have same := innerBoundary_samples_reverse G cap bank index owner sampleStage
  exact contact_cancel_at G cap (model := model) primitive (queries G cap bank)
    sampleStage contact same.1 same.2

end CornerBank
end FaceQuery
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
