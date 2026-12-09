module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.RowSeam.Payments
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.RowSeam.OuterBudget
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Select a fixed-slope cap's observation stage from its exact retained primitive -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound denseLipschitzBound_pos)
open Purelib.Data.Rat.Fraction.Order.Field (div_pos_direct)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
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
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

namespace FaceQuery

namespace CornerBank

variable {modelSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}

variable {coefficients : GaussianVector curve.differentialDimension}

set_option cleanup.letToHave false in
/-- The original outer row comparisons at the slope of one retained cap primitive.

The comparisons use the original stationary corner query bank. The model
and its evaluation at zero are held independently of the observation
stage chosen from the two-sided comparison indices.
-/
@[expose] public def FixedSlopeOuterPayments (bank : CornerBank G cap)
    (support : modelSource.FixedSlopeSupport higher) (rows : curve.RowPolynomials coefficients)
    (depth firstStart lastStart : Nat) (target : Fraction.Rational) : Type _ :=
  (cached : support.CornerPrimitive rows depth) ×
    RowOuterPayments G cap (queries G cap bank) firstStart lastStart
      (target / denseLipschitzBound cached.1.value support.cap.box)

set_option cleanup.letToHave false in
/-- Prepare one primitive and the original two-sided row comparisons on its fixed support. -/
public def prepareFixedSlopeOuterPayments (bank : CornerBank G cap)
    (support : modelSource.FixedSlopeSupport higher) (rows : curve.RowPolynomials coefficients)
    (depth firstStart lastStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    FixedSlopeOuterPayments G cap bank support rows depth firstStart lastStart target :=
  let cached := support.prepareCornerPrimitive rows depth
  let slope := denseLipschitzBound cached.1.value support.cap.box
  ⟨cached, prepareRowOuterPayments G cap (queries G cap bank) firstStart lastStart (target / slope)
    (div_pos_direct positive (denseLipschitzBound_pos cached.1.value support.cap.box))⟩

namespace FixedSlopeOuterPayments

variable {bank : CornerBank G cap} {support : modelSource.FixedSlopeSupport higher}
  {rows : curve.RowPolynomials coefficients} {depth firstStart lastStart : Nat} {target : Fraction.Rational}

/-- The observation stage above all original comparison indices and the supplied floor. -/
public def stage (paid : FixedSlopeOuterPayments G cap bank support rows depth firstStart lastStart target)
    (floor : Nat) : Nat :=
  RowOuterPayments.stage paid.2 floor

set_option cleanup.letToHave false in
/-- Fill the original cap table with the retained primitive and zero cache. -/
public def observe (paid : FixedSlopeOuterPayments G cap bank support rows depth firstStart lastStart target)
    (radiusBound : overlaps.cap.radius * 2 ≤ support.cap.radius) (sampleStage : Nat) :
    (observed : SupportedReadings G cap bank support sampleStage) ×
    {table : support.CornerValues rows observed.val.val depth // table.primitive = paid.1.1} :=
  let observed := supportedReadings G cap bank support radiusBound sampleStage
  ⟨observed, Cap.FixedSlopeSupport.CornerPrimitive.fill support paid.1 observed.val.val⟩

set_option cleanup.letToHave false in
/-- Each original outer pair observes the tolerance paid from the same primitive's slope. -/
public theorem samples_lt (paid : FixedSlopeOuterPayments G cap bank support rows depth firstStart lastStart target)
    (floor sampleStage : Nat) (later : stage G cap paid floor ≤ sampleStage)
    (index : Fin G.collar.count) :
    let contact := PreparedCapAt.rowContact G cap index
    let first := chartParameter G cap (queries G cap bank contact.left.source contact.left.last) sampleStage
    let last := chartParameter G cap (queries G cap bank contact.right.source contact.right.first) sampleStage
    normSq (first - last) < target / denseLipschitzBound paid.1.1.value support.cap.box := by
  intro contact first last
  let payment := DependentVector.get paid.2 index
  have paidStage := RowOuterPayments.stage_pays paid.2 floor index
  exact row_outer_samples_paid G cap (queries G cap bank) index payment
    (paidStage.1.trans later) (paidStage.2.trans later)

end FixedSlopeOuterPayments
end CornerBank
end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
