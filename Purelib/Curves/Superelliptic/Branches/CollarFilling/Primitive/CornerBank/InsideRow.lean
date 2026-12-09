module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.Annular
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.InsideRow
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.FanSeam
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Diagonal
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.OuterCorner

/-! # Cancellation at the original contacts inside each annular row -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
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

/-- Closed unit-interval witness for `0`, factored outside the `PreparedCap` telescope. -/
private theorem zero_unit_inside : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 := by decide

/-- Closed unit-interval witness for `1`, factored outside the `PreparedCap` telescope. -/
private theorem one_unit_inside : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1 := by decide

/-- Closed unit-interval witness for `1 - 0`, factored outside the `PreparedCap` telescope. -/
private theorem one_sub_zero_inside : 0 ≤ 1 - (0 : Fraction.Rational) ∧ 1 - (0 : Fraction.Rational) ≤ 1 := by decide

/-- Closed unit-interval witness for `1 - 1`, factored outside the `PreparedCap` telescope. -/
private theorem one_sub_one_inside : 0 ≤ 1 - (1 : Fraction.Rational) ∧ 1 - (1 : Fraction.Rational) ≤ 1 := by decide

attribute [local irreducible]
  SeparatedBalancedPreparation.localPreparation
  PreparedCapAt.triangles
  PreparedCapAt.interior
  PreparedCapAt.annularIndex
  FaceQuery
  FaceQuery.CornerBank
  FaceQuery.chartParameter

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

variable {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {stage : Nat} {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}

set_option cleanup.letToHave false in
/-- The original fan contact reads reversed parameters at the common observation stage. -/
public theorem fanContact_samples_reverse (bank : CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin cap.interior) (sampleStage : Nat) :
    let contact := PreparedCapAt.fanContact G cap index fan
    let read (face : Fin cap.triangles.length) (corner : Fin 3) :=
      chartParameter G cap (queries G cap bank face corner) sampleStage
    read contact.right.source contact.right.first = read contact.left.source contact.left.last ∧
      read contact.right.source contact.right.last = read contact.left.source contact.left.first := by
  intro contact read
  let first := fan.castSucc.castSucc
  let last := fan.succ.castSucc
  have firstOuter := chartParameter_annular G cap bank index first 1 sampleStage
  have firstInner := chartParameter_annular G cap bank index first 2 sampleStage
  have lastOuter := chartParameter_annular G cap bank index last 0 sampleStage
  have lastInner := chartParameter_annular G cap bank index last 2 sampleStage
  have inner := AnnularQuery.fan_seam_input_sample G cap index fan 0 one_unit_inside one_sub_zero_inside sampleStage
  have outer := AnnularQuery.fan_seam_input_sample G cap index fan 1 one_unit_inside one_sub_one_inside sampleStage
  have nativeFirst := AnnularQuery.fan_zero_outer_sample G cap index fan.succ 1 0
    zero_unit_inside one_unit_inside zero_unit_inside sampleStage
  exact ⟨(lastInner.trans (inner.symm.trans firstInner.symm)),
    (lastOuter.trans (nativeFirst.symm.trans (outer.symm.trans firstOuter.symm)))⟩

set_option cleanup.letToHave false in
/-- The two original fan sources cancel at any common sampling stage of the same cap primitive. -/
public theorem fanContact_cancel (bank : CornerBank G cap)
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (index : Fin G.collar.count) (fan : Fin cap.interior) (sampleStage : Nat) :
    let contact := PreparedCapAt.fanContact G cap index fan
    let values := cornerValuesAt G cap primitive (queries G cap bank) sampleStage
    contact.left.increment values + contact.right.increment values = 0 := by
  intro contact values
  have sameEnds := fanContact_samples_reverse G cap bank index fan sampleStage
  exact contact_cancel_at G cap (model := model) primitive (queries G cap bank) sampleStage contact
    sameEnds.1 sameEnds.2

set_option cleanup.letToHave false in
/-- The original diagonal contact reads reversed parameters at the common observation stage. -/
public theorem diagonalContact_samples_reverse (bank : CornerBank G cap)
    (index : Fin G.collar.count) (sampleStage : Nat) :
    let contact := PreparedCapAt.diagonalContact G cap index
    let read (face : Fin cap.triangles.length) (corner : Fin 3) :=
      chartParameter G cap (queries G cap bank face corner) sampleStage
    read contact.right.source contact.right.first = read contact.left.source contact.left.last ∧
      read contact.right.source contact.right.last = read contact.left.source contact.left.first := by
  intro contact read
  let fan : Fin (cap.interior + 1) := ⟨0, Nat.succ_pos cap.interior⟩
  let last := Fin.last (cap.interior + 1)
  have firstOuter := chartParameter_annular G cap bank index fan.castSucc 0 sampleStage
  have firstInner := chartParameter_annular G cap bank index fan.castSucc 2 sampleStage
  have lastOuter := chartParameter_annular G cap bank index last 0 sampleStage
  have lastInner := chartParameter_annular G cap bank index last 1 sampleStage
  have outer := AnnularQuery.diagonal_input_sample G cap index 0
    zero_unit_inside one_unit_inside zero_unit_inside sampleStage
  have inner := AnnularQuery.diagonal_input_sample G cap index 1
    one_unit_inside one_unit_inside zero_unit_inside sampleStage
  have nativeFirst := AnnularQuery.fan_zero_outer_sample G cap index fan 0 1
    zero_unit_inside zero_unit_inside one_unit_inside sampleStage
  exact ⟨(lastOuter.trans (outer.symm.trans (nativeFirst.symm.trans firstOuter.symm))),
    (lastInner.trans (inner.symm.trans firstInner.symm))⟩

set_option cleanup.letToHave false in
/-- Both original directed diagonals cancel in the stored cap corner bank at the supplied sample stage. -/
public theorem diagonalContact_cancel (bank : CornerBank G cap)
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (index : Fin G.collar.count) (sampleStage : Nat) :
    let contact := PreparedCapAt.diagonalContact G cap index
    let values := cornerValuesAt G cap primitive (queries G cap bank) sampleStage
    contact.left.increment values + contact.right.increment values = 0 := by
  intro contact values
  have sameEnds := diagonalContact_samples_reverse G cap bank index sampleStage
  exact contact_cancel_at G cap (model := model) primitive (queries G cap bank) sampleStage contact
    sameEnds.1 sameEnds.2

end CornerBank
end FaceQuery
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
