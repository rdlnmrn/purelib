module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.RowSeam
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.RowSeam.OuterBudget
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.RowSeamOuterQueries.Box
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field

/-! The paid primitive mismatch of a native row contact at a later common observation stage. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Primitive.Certificate (DensePrimitive)
open Bounds.Box (denseLipschitzBound denseLipschitzBound_pos normSq_eval_sub_eval_le_denseLipschitzBound)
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

set_option cleanup.letToHave false in
/-- A paid outer row comparison bounds the fixed primitive's actual signed row mismatch.

The same original inner corner cancels exactly. Both outer observations
stay in the retained cap box and satisfy the paid chart displacement.
The supplied slope is the original fixed primitive's box multiplier.
-/
public theorem row_increment_paid {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {stage : Nat}
    {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (queries : CornerQueries G cap) (index : Fin G.collar.count)
    (slope : Fraction.Rational) (slope_eq : slope = denseLipschitzBound primitive.value overlaps.cap.box)
    {firstStart lastStart : Nat} {target : Fraction.Rational}
    (payment :
      let outer := rowOuterQueries G cap queries index
      Comparison outer.1.2.2.input.toApproximation outer.2.2.2.input.toApproximation
        firstStart lastStart (target / slope))
    (sampleStage : Nat) (firstLater : payment.leftIndex ≤ sampleStage)
    (lastLater : payment.rightIndex ≤ sampleStage) :
    let contact := PreparedCapAt.rowContact G cap index
    contact.mismatch (cornerValuesAt G cap primitive queries sampleStage) < target := by
  intro contact
  let outer := rowOuterQueries G cap queries index
  let first := outer.1.2.2.input.sample sampleStage
  let last := outer.2.2.2.input.sample sampleStage
  have outside := row_outer_parameters G cap queries index sampleStage sampleStage
  have inside := row_outer_in_cap G cap queries index sampleStage sampleStage
  have close : normSq (first - last) < target / slope := payment.close firstLater lastLater
  have slopePos : 0 < slope := (denseLipschitzBound_pos primitive.value overlaps.cap.box).trans_eq slope_eq.symm
  have bounded : normSq (primitive.value.eval first - primitive.value.eval last) ≤
      slope * normSq (first - last) :=
    (normSq_eval_sub_eval_le_denseLipschitzBound primitive.value inside.1 inside.2).trans_eq
      (congrArg (fun factor => factor * normSq (first - last)) slope_eq.symm)
  have strict : slope * normSq (first - last) < target :=
    (Fraction.Field.mul_comm slope _).trans_lt ((Fraction.Order.Field.lt_div_iff_pos slopePos).mp close)
  change normSq (contact.left.increment (cornerValuesAt G cap primitive queries sampleStage) +
    contact.right.increment (cornerValuesAt G cap primitive queries sampleStage)) < target
  rw [row_increment_at_eq_outer, cornerValuesAt_get, cornerValuesAt_get, outside.1, outside.2]
  exact bounded.trans_lt strict

end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
