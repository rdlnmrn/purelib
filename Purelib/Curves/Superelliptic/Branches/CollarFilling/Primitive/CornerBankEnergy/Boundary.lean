module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnularEnergy.Total
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Polynomial
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.InnerEdge
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecant
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankInnerEnergy.Total
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant.Total
import Purelib.Tactic.Ring
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Sum

/-! # Whole-cap signed loss controlled by the original boundary -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Integration.Energy
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction.Order
open Primitive.Certificate (DensePrimitive)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

open BoundaryCurve.Preparation.StripCoordinate

variable {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
  {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

/-- The signed cap loss computed from its original annular and inner edge scales.

Each original source packet pays its outer length coefficient once and
its inner length coefficient twice. The containing box bounds the long
sides, and the same primitive polynomial supplies the Lipschitz bound.
-/
@[expose] public def capBoundaryLoss
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial) (support envelope : Box) : Fraction.Rational :=
  Bounds.Box.denseLipschitzBound polynomial envelope * (support.widthX + support.widthY) *
    (sumFin (outerPacketScale cycle) + 2 * ((cycle.edges.length : Fraction.Rational) * G.innerSecantCoefficient))

set_option cleanup.letToHave false in
/-- Both original cap regions pay their signed energy from the retained boundary coefficients.

The annular and filling estimates use the same stored query bank and
observation. The original native face partition joins those exact sums.
-/
public theorem cap_polynomial_energy_lower_of_boundary_edges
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

    (bank : CornerBank G cap)
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    {support envelope : Box} (strict : overlaps.cap.box.StrictInterior support)
    (supportGap : overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support)
    (refines : support.Refines envelope)
    (requests : (row : Fin G.collar.count) → (fan : Fin (cap.interior + 1)) →
      AnnularQuery.FanSecantRequest G cap row fan)
    (sampleStage : Nat) (later : ∀ row fan, (requests row fan).stage ≤ sampleStage) :
    let energy (native : Fin cap.triangles.length) :=
      polynomialCornerEnergy G cap bank polynomial sampleStage native
    show Prop from -capBoundaryLoss G polynomial support envelope ≤ sumFin energy := by
  intro energy
  let horizontal := support.widthX
  let vertical := support.widthY
  let long := horizontal + vertical
  let slope := Bounds.Box.denseLipschitzBound polynomial envelope
  let outer := sumFin (outerPacketScale cycle)
  let inner := (cycle.edges.length : Fraction.Rational) * G.innerSecantCoefficient
  have xNonnegative : 0 ≤ horizontal := Arithmetic.sub_nonneg_direct support.x_valid
  have yNonnegative : 0 ≤ vertical := Arithmetic.sub_nonneg_direct support.y_valid
  have nonnegative : 0 ≤ long := add_nonneg xNonnegative yNonnegative
  have diagonal : support.diagonalSq ≤ long ^ 2 := by
    rw [Box.diagonalSq_eq_original]
    change horizontal ^ 2 + vertical ^ 2 ≤ long ^ 2
    apply Arithmetic.le_of_sub_nonneg_direct
    have product := Arithmetic.mul_nonneg_direct (show 0 ≤ (2 : Fraction.Rational) by decide)
      (Arithmetic.mul_nonneg_direct xNonnegative yNonnegative)
    exact product.trans_eq (by dsimp only [long]; ring1)
  let outerRow (row : Fin G.collar.count) :=
    sumFin (fun slot : Fin (cap.interior + 2) => energy (cap.annularIndex row slot))
  let innerFace (face : Fin (G.collar.count - 3 + 1)) :=
    energy (cap.innerFaceIndex face)
  have annularPaid : -(slope * long * (outer + inner)) ≤ sumFin outerRow :=
    annular_polynomial_energy_lower_of_paid_edges G cap bank polynomial strict supportGap
      refines requests sampleStage later long nonnegative diagonal
  have innerPaid : -(slope * long * inner) ≤ sumFin innerFace := by
    have actual := inner_polynomial_energy_lower_of_edges G cap bank polynomial strict supportGap
      refines sampleStage long nonnegative diagonal
    exact (congrArg (fun total => -(slope * long * total))
      (sum_joinedHalfStep_mul G G.innerSecantCoefficient)).symm.le.trans actual
  calc
    _ = -(slope * long * (outer + inner)) + -(slope * long * inner) := by
      change -(slope * long * (outer + 2 * inner)) = _
      ring1
    _ ≤ sumFin outerRow + sumFin innerFace := Arithmetic.add_le_add_direct annularPaid innerPaid
    _ = _ := (cap.sumFin_faces energy).symm

set_option cleanup.letToHave false in
/-- Both original cap regions pay their signed energy from the retained boundary coefficients.

The annular and filling estimates use the same stored query bank and
observation. The original native face partition joins those exact sums.
-/
public theorem cap_primitive_energy_lower_of_boundary_edges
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

    (bank : CornerBank G cap)
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {centerStage : Nat} {model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    {support envelope : Box} (strict : overlaps.cap.box.StrictInterior support)
    (supportGap : overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support)
    (refines : support.Refines envelope)
    (requests : (row : Fin G.collar.count) → (fan : Fin (cap.interior + 1)) →
      AnnularQuery.FanSecantRequest G cap row fan)
    (sampleStage : Nat) (later : ∀ row fan, (requests row fan).stage ≤ sampleStage) :
    let values := cornerValuesAt G cap (model := model) primitive (queries G cap bank) sampleStage
    let energy (native : Fin cap.triangles.length) :=
      let ordered := values native
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (ordered 0))
        (Polygon.energyPrimitivePoint (ordered 1)) (Polygon.energyPrimitivePoint (ordered 2))
    show Prop from -capBoundaryLoss G primitive.value support envelope ≤ sumFin energy := by
  intro values energy
  have paid := cap_polynomial_energy_lower_of_boundary_edges G cap bank primitive.value
    strict supportGap refines requests sampleStage later
  exact paid.trans_eq (sumFin_congr (fun face =>
    primitiveCornerEnergy_eq G cap bank (model := model) primitive sampleStage face)).symm

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
