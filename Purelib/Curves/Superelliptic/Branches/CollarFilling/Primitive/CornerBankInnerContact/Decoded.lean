module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.InnerContact.Preimage
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.InnerContact
import Purelib.Data.Gaussian.Norm.Basic

/-! # Cancellation of contacts decoded within the original inner filling -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)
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
/-- The actual decoded inner contact uses the reversed samples of the two original saved sides. -/
public theorem innerContact_samples_reverse_of_decode
    (bank : CornerBank G cap)
    (boundary : fineExteriors.HoleBoundary neighbors hole)
    (actual : SourceContact cap.indexed.faces)
    (leftFace rightFace : Fin (G.collar.count - 3 + 1))
    (first : cap.decodeFace actual.left.source = Sum.inr leftFace)
    (last : cap.decodeFace actual.right.source = Sum.inr rightFace)
    (sampleStage : Nat) :
    let read (face : Fin cap.triangles.length) (corner : Fin 3) :=
      chartParameter G cap (queries G cap bank face corner) sampleStage
    read actual.right.source actual.right.first = read actual.left.source actual.left.last ∧
      read actual.right.source actual.right.last = read actual.left.source actual.left.first := by
  let left := SourceEdge.mk leftFace actual.left.first actual.left.last
  let right := SourceEdge.mk rightFace actual.right.first actual.right.last
  have opposite := PreparedCapAt.innerContact_opposite_of_decode G cap boundary actual leftFace rightFace first last
  let original : SourceContact cap.subdivisionTail.fillingTail.inner.2.val.1.val.faces := ⟨left, right, opposite⟩
  let included := PreparedCapAt.embedInnerContact G cap original
  have firstRead : included.left = actual.left :=
    PreparedCapAt.embedInnerSource_of_decode G cap actual.left leftFace first
  have lastRead : included.right = actual.right :=
    PreparedCapAt.embedInnerSource_of_decode G cap actual.right rightFace last
  let read (face : Fin cap.triangles.length) (corner : Fin 3) :=
    chartParameter G cap (queries G cap bank face corner) sampleStage
  let startRead (edge : SourceEdge cap.triangles.length) := read edge.source edge.first
  let finishRead (edge : SourceEdge cap.triangles.length) := read edge.source edge.last
  have reverse := innerContact_samples_reverse G cap bank original sampleStage
  exact ⟨(congrArg startRead lastRead).symm.trans (reverse.1.trans (congrArg finishRead firstRead)),
    (congrArg finishRead lastRead).symm.trans (reverse.2.trans (congrArg startRead firstRead))⟩

set_option cleanup.letToHave false in
/-- A decoded inner filling contact has zero mismatch in the actual prepared cap table.

Both attached input sides retain their original ordered corners. Their
decoded filling contact uses the same stationary queries and branch
primitive as the supplied cap occurrence.
-/
public theorem innerContact_mismatch_zero_of_decode {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {stage : Nat}
    {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (bank : CornerBank G cap) (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (boundary : fineExteriors.HoleBoundary neighbors hole)
    (actual : SourceContact cap.indexed.faces)
    (leftFace rightFace : Fin (G.collar.count - 3 + 1))
    (first : cap.decodeFace actual.left.source = Sum.inr leftFace)
    (last : cap.decodeFace actual.right.source = Sum.inr rightFace)
    (sampleStage : Nat) :
    actual.mismatch (cornerValuesAt G cap primitive (queries G cap bank) sampleStage) = 0 := by
  have reverse := innerContact_samples_reverse_of_decode G cap bank boundary actual leftFace rightFace
    first last sampleStage
  have cancel := contact_cancel_at G cap (model := model) primitive (queries G cap bank) sampleStage actual
    reverse.1 reverse.2
  exact (congrArg normSq cancel).trans normSq_zero

end CornerBank
end FaceQuery
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
