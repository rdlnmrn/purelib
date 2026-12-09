module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Integration.Energy.AffineTriangle
import Purelib.Tactic.Ring

/-! # Polynomial energy of the original native corner readings -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Integration.Energy.Polygon (energyPrimitivePoint)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Energy.AffineTriangle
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
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

namespace FaceQuery.CornerBank

/-- Evaluate the signed triangle energy of the same polynomial at three original native corners.

The actual saved stationary queries are read at the supplied observation
stage. The result refers only to the polynomial and its physical parameter
readings.
-/
@[expose] public def polynomialCornerEnergy (bank : CornerBank G cap)
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (stage : Nat) (face : Fin cap.triangles.length) : Fraction.Rational :=
  let read (corner : Fin 3) := energyPrimitivePoint
    (polynomial.eval (chartParameter G cap (queries G cap bank face corner) stage))
  primitiveTriangleEnergy (read 0) (read 1) (read 2)

/-- The original branch primitive gives the energy of its own polynomial at the same native queries. -/
public theorem primitiveCornerEnergy_eq (bank : CornerBank G cap)
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {centerStage : Nat} {model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (stage : Nat) (face : Fin cap.triangles.length) :
    let values := cornerValuesAt G cap (model := model) primitive (queries G cap bank) stage face
    primitiveTriangleEnergy (energyPrimitivePoint (values 0)) (energyPrimitivePoint (values 1))
      (energyPrimitivePoint (values 2)) =
        polynomialCornerEnergy G cap bank primitive.value stage face := by
  intro values
  have read (corner : Fin 3) :=
    cornerValuesAt_get G cap (model := model) primitive (queries G cap bank) stage face corner
  change primitiveTriangleEnergy (energyPrimitivePoint (values 0)) (energyPrimitivePoint (values 1))
    (energyPrimitivePoint (values 2)) = _
  unfold polynomialCornerEnergy
  rw [read 0, read 1, read 2]

/-- Subtracting one common value preserves the signed energy at the same three native queries.

Each readback refers to the displayed polynomial at the retained face
and stationary corner. Centering leaves both directed increments intact.
-/
public theorem centeredCornerEnergy_eq (bank : CornerBank G cap)
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial) (stage : Nat)
    (face : Fin cap.triangles.length) (values : PrimitiveValues 3) (center : Canonical)
    (read : ∀ corner, values corner =
      polynomial.eval (chartParameter G cap (queries G cap bank face corner) stage) - center) :
    primitiveTriangleEnergy (energyPrimitivePoint (values 0)) (energyPrimitivePoint (values 1))
      (energyPrimitivePoint (values 2)) = polynomialCornerEnergy G cap bank polynomial stage face := by
  rw [read 0, read 1, read 2]
  unfold polynomialCornerEnergy
  rw [primitiveTriangleEnergy_energyPrimitivePoint_eq_crossEnergy,
    primitiveTriangleEnergy_energyPrimitivePoint_eq_crossEnergy]
  exact congrArg₂ crossEnergy (by ring1) (by ring1)

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
