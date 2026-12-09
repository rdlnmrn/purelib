module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.OuterEdge.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.OuterEdge
import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Pullback
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Pullback
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Observations
import Purelib.Curves.Superelliptic.Branches.CollarFilling.OuterWall.Parameters.Fibre
import Purelib.Curves.Superelliptic.Charts.Branch.Inverse

/-! # Signed pullback on the saved fixed-slope fan side -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive (signedPullbackError)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Primitive.Certificate (DensePrimitive)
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
/-- Bound a saved fixed-slope fan increment against the opposite affine primitive.

The chart points are the original two stationary fan corners of the
supplied table. Their support membership and the first point's apartness
are read from the same fan. Both affine evaluations use the supplied
primitive and its original start and stop.
-/
public theorem fixedSlope_fan_pullback_error (bank : CornerBank G cap)
    (support : modelSource.FixedSlopeSupport higher) (rows : curve.RowPolynomials coefficients)
    {sampleStage depth : Nat}
    (table : (readings : SupportedReadings G cap bank support sampleStage) ×
      support.CornerValues rows readings.val.val depth)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
    (pointStage : Nat) (paid : quarterRadius 1 pointStage ≤ support.anchor.targetBudget)
    {ordinaryCoefficient : Basic.CanonicalCoefficients.CoefficientPolynomial} {ordinaryBox : Box}
    (ordinary : DensePrimitive ordinaryCoefficient ordinaryBox) {ordinaryStart ordinaryStop : Canonical}
    (ordinaryStartInside : ordinaryBox.Contains ordinaryStart)
    (ordinaryStopInside : ordinaryBox.Contains ordinaryStop) :
    let face := cap.annularIndex index fan.castSucc
    let side : SourceEdge cap.triangles.length := ⟨face, 0, 1⟩
    let endpoints := fanOuterCorners G cap (queries G cap bank) index fan zeroUnit oneUnit
    let first := endpoints.1.2.2.input.sample sampleStage
    let last := endpoints.2.2.2.input.sample sampleStage
    let same := overlaps.cap.neighborhoods_eq.trans support.cap.neighborhoods_eq.symm
    let coordinate := Coordinate.castNeighborhoods
      (BoundaryCurve.Preparation.StripCoordinate.coordinateAt endpoints.1.2.2 sampleStage) same
    let base := coordinate.paidReading pointStage
    let reading := sumFin (fun row => (rows.val row).eval base * first⁻¹ ^ (row.val + 1))
    let slope := coordinate.paidSlope.sample pointStage
    normSq (side.increment (fun row => table.2.values.get row) +
        (ordinary.value.eval ordinaryStop - ordinary.value.eval ordinaryStart)) ≤
      signedPullbackError table.2.primitive ordinary first last ordinaryStart ordinaryStop slope (reading * slope)
        (rows.polynomialDensityError support.anchor support.cap.box (2 * depth) depth pointStage) := by
  intro face side endpoints first last same coordinate base reading slope
  have outerClock := AnnularQuery.fan_outer_fibre G cap index fan 0 zeroUnit zeroUnit endpoints.1
  have nonzero : first ≠ 0 :=
    BoundaryCurve.Preparation.StripCoordinate.outer_nonzero endpoints.1.2.2 outerClock sampleStage
  have capRead := fixedSlope_fan_outerEdge G cap bank support rows table index fan zeroUnit oneUnit
  have bound := support.signed_pullback_error rows capRead.1 capRead.2.1 coordinate nonzero
    (2 * depth) depth pointStage paid table.2.primitive ordinary ordinaryStartInside ordinaryStopInside
  have read := congrArg (fun value => normSq (value +
    (ordinary.value.eval ordinaryStop - ordinary.value.eval ordinaryStart))) capRead.2.2
  exact read.trans_le bound

end CornerBank
end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
