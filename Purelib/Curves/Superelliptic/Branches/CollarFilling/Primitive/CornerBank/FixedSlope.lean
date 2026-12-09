module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.Readings
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.CornerValues
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankFixedSlope.Support

/-! # The shared fixed-slope primitive on the original native cap corner bank -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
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

/-- A physical corner table with its original parameter readings inside the same fixed model cap. -/
@[expose] public def SupportedReadings (bank : CornerBank G cap)
    (support : modelSource.FixedSlopeSupport higher) (sampleStage : Nat) : Type :=
  {readings : ParameterReadings G cap bank sampleStage //
    ∀ face corner, support.cap.box.Contains (readings.val.get face corner)}

set_option cleanup.letToHave false in
/-- Read the original stationary corners inside the retained fixed model cap. -/
public def supportedReadings (bank : CornerBank G cap)
    (support : modelSource.FixedSlopeSupport higher) (radiusBound : overlaps.cap.radius * 2 ≤ support.cap.radius)
    (sampleStage : Nat) : SupportedReadings G cap bank support sampleStage := by
  let coordinates := parameterReadings G cap bank sampleStage
  have inside (face : Fin cap.triangles.length) (corner : Fin 3) :
      support.cap.box.Contains (coordinates.val.get face corner) :=
    (coordinates.property face corner).symm ▸ fixedSlope_reading_inside G cap bank support radiusBound face corner
      sampleStage
  exact ⟨coordinates, inside⟩

set_option cleanup.letToHave false in
/-- Keep the original corner observations and evaluate them with one shared modeled primitive.

The physical radius pays support membership for every saved corner.
The single finite primitive and its zero reading are retained outside
the original face and corner folds at this independent model depth.
-/
public def prepareFixedSlopeValues (bank : CornerBank G cap)
    (support : modelSource.FixedSlopeSupport higher) (radiusBound : overlaps.cap.radius * 2 ≤ support.cap.radius)
    (rows : curve.RowPolynomials coefficients) (sampleStage depth : Nat) :
    (readings : SupportedReadings G cap bank support sampleStage) ×
      support.CornerValues rows readings.val.val depth := by
  let readings := supportedReadings G cap bank support radiusBound sampleStage
  exact ⟨readings, support.prepareCornerValues rows readings.val.val depth⟩

/-- Read the centered primitive at the literal stationary query of this original face and corner. -/
public theorem prepareFixedSlopeValues_readback (bank : CornerBank G cap)
    (support : modelSource.FixedSlopeSupport higher) (radiusBound : overlaps.cap.radius * 2 ≤ support.cap.radius)
    (rows : curve.RowPolynomials coefficients) (sampleStage depth : Nat)
    (face : Fin cap.triangles.length) (corner : Fin 3) :
    let table := prepareFixedSlopeValues G cap bank support radiusBound rows sampleStage depth
    table.2.values.get face corner =
      table.2.primitive.value.eval (chartParameter G cap (queries G cap bank face corner) sampleStage) -
        table.2.primitive.value.eval 0 := by
  intro table
  exact (table.2.value_eq face corner).trans
    (congrArg₂ (· - ·)
      (congrArg (fun point : Canonical => table.2.primitive.value.eval point) (table.1.val.property face corner))
      table.2.zeroValue.property)

/-- The shared native corner reading is the coherent point program at its exact retained parameter and depth. -/
public theorem prepareFixedSlopeValues_stage (bank : CornerBank G cap)
    (support : modelSource.FixedSlopeSupport higher) (radiusBound : overlaps.cap.radius * 2 ≤ support.cap.radius)
    (rows : curve.RowPolynomials coefficients) (sampleStage depth : Nat)
    (face : Fin cap.triangles.length) (corner : Fin 3) :
    let table := prepareFixedSlopeValues G cap bank support radiusBound rows sampleStage depth
    let program := support.preparePrimitiveProgram rows (table.1.val.val.get face corner) (table.1.property face corner)
    table.2.values.get face corner = (program.stage depth).sample := by
  intro table program
  exact support.prepareCornerValues_point_sample rows table.1.val.val depth face corner (table.1.property face corner)

end CornerBank
end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
