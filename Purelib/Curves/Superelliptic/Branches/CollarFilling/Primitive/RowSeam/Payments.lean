module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.RowSeam.OuterBudget
public import Purelib.Data.Vector.Dependent
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Retained finite budgets for the original cap's consecutive row seams -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction.Order.Field (div_pos_direct)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Primitive.Certificate (DensePrimitive)
open Bounds.Box (denseLipschitzBound denseLipschitzBound_pos)
open Purelib.RootIsolation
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
/-- The actual comparison type for the two outer inputs at one original row seam. -/
@[expose] public def RowOuterComparison (queries : CornerQueries G cap)
    (firstStart lastStart : Nat) (target : Fraction.Rational)
    (row : Fin G.collar.count) : Type :=
  let outer := rowOuterQueries G cap queries row
  Comparison outer.1.2.2.input.toApproximation outer.2.2.2.input.toApproximation firstStart lastStart target

/-- Every original row seam retains the comparison of its two actual outer corner inputs. -/
@[expose] public def RowOuterPayments (queries : CornerQueries G cap)
    (firstStart lastStart : Nat) (target : Fraction.Rational) : Type 1 :=
  DependentVector (RowOuterComparison G cap queries firstStart lastStart target)

set_option cleanup.letToHave false in
/-- Materialize all original row comparisons at the supplied positive chart tolerance. -/
public def prepareRowOuterPayments (queries : CornerQueries G cap)
    (firstStart lastStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    RowOuterPayments G cap queries firstStart lastStart target :=
  DependentVector.ofFn (size := G.collar.count)
    (fun row => rowOuterBudget G cap queries row firstStart lastStart target positive)

namespace RowOuterPayments

variable {G cap} {queries : CornerQueries G cap}
  {firstStart lastStart : Nat} {target : Fraction.Rational}

set_option cleanup.letToHave false in
/-- Select one common observation stage above every retained comparison index and the supplied floor. -/
public def stage (payments : RowOuterPayments G cap queries firstStart lastStart target)
    (floor : Nat) : Nat :=
  max floor (DependentVector.maximum (fun _ payment => max payment.leftIndex payment.rightIndex) payments)

set_option cleanup.letToHave false in
/-- The common stage pays both original indices of every exact retained row comparison. -/
public theorem stage_pays (payments : RowOuterPayments G cap queries firstStart lastStart target)
    (floor : Nat) (row : Fin G.collar.count) :
    let payment := DependentVector.get payments row
    payment.leftIndex ≤ payments.stage floor ∧ payment.rightIndex ≤ payments.stage floor := by
  let weight (row : Fin G.collar.count)
      (payment : RowOuterComparison G cap queries firstStart lastStart target row) :=
    max payment.leftIndex payment.rightIndex
  have highest := DependentVector.get_le_maximum weight payments row
  have above := highest.trans (Nat.Order.le_max_right floor _)
  exact ⟨(Nat.Order.le_max_left _ _).trans above, (Nat.Order.le_max_right _ _).trans above⟩

end RowOuterPayments

set_option cleanup.letToHave false in
/-- Pay every original row's chart comparison using one retained slope of the same primitive.

The primitive stays fixed at its density model's stage. The finite
comparison bank uses the exact retained box slope to divide the target
once and stores each row's original left and right indices.
-/
public def preparePrimitiveRowOuterPayments
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {modelStage : Nat}
    {model : rows.BranchPolynomial overlaps.cap.center.coordinate modelStage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (queries : CornerQueries G cap)
    (firstStart lastStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    (slope : {value : Fraction.Rational // value = denseLipschitzBound primitive.value overlaps.cap.box}) ×
      RowOuterPayments G cap queries firstStart lastStart (target / slope.val) :=
  let slope := denseLipschitzBound primitive.value overlaps.cap.box
  let paid := prepareRowOuterPayments G cap queries firstStart lastStart (target / slope)
    (div_pos_direct positive (denseLipschitzBound_pos primitive.value overlaps.cap.box))
  ⟨⟨slope, rfl⟩, paid⟩

end FaceQuery
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
