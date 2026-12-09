module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.OuterEdge
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.AnnularReadback
import Purelib.Tactic.Ring

/-! # The original fan increment of the fixed cap primitive -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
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
/-- The original outer fan side reads two endpoints of the same saved fixed-slope primitive.

The retained corner bank pays support membership at the two literal annular
readings. The same saved center evaluation cancels from the signed increment.
-/
public theorem fixedSlope_fan_outerEdge (bank : CornerBank G cap)
    (support : modelSource.FixedSlopeSupport higher) (rows : curve.RowPolynomials coefficients)
    {sampleStage depth : Nat}
    (table : (readings : SupportedReadings G cap bank support sampleStage) ×
      support.CornerValues rows readings.val.val depth)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1) :
    let face := cap.annularIndex index fan.castSucc
    let endpoints := fanOuterCorners G cap (queries G cap bank) index fan zeroUnit oneUnit
    let first := endpoints.1.2.2.input.sample sampleStage
    let last := endpoints.2.2.2.input.sample sampleStage
    support.cap.box.Contains first ∧ support.cap.box.Contains last ∧
      (⟨face, 0, 1⟩ : SourceEdge cap.triangles.length).increment (fun row => table.2.values.get row) =
        table.2.primitive.value.eval last - table.2.primitive.value.eval first := by
  intro face endpoints first last
  let stationary := queries G cap bank
  have firstParameter := chartParameter_annular G cap index fan.castSucc 0 0 zeroUnit zeroUnit
    (stationary face 0) sampleStage
  have lastParameter := chartParameter_annular G cap index fan.castSucc 1 0 oneUnit zeroUnit
    (stationary face 1) sampleStage
  have firstRead : table.1.val.val.get face 0 = first :=
    (table.1.val.property face 0).trans firstParameter
  have lastRead : table.1.val.val.get face 1 = last :=
    (table.1.val.property face 1).trans lastParameter
  let evaluate (point : Canonical) := table.2.primitive.value.eval point
  let zero := table.2.zeroValue.val
  have firstValue : table.2.values.get face 0 = evaluate first - zero :=
    (table.2.value_eq face 0).trans (congrArg (fun point => evaluate point - zero) firstRead)
  have lastValue : table.2.values.get face 1 = evaluate last - zero :=
    (table.2.value_eq face 1).trans (congrArg (fun point => evaluate point - zero) lastRead)
  refine ⟨(congrArg support.cap.box.Contains firstRead).mp (table.1.property face 0),
    (congrArg support.cap.box.Contains lastRead).mp (table.1.property face 1), ?_⟩
  change table.2.values.get face 1 - table.2.values.get face 0 = evaluate last - evaluate first
  exact (congrArg₂ (· - ·) lastValue firstValue).trans (by ring1)

end CornerBank
end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
