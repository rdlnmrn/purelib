module
public import Purelib.Integration.Energy.AffineTriangle

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.Energy
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecant.Cap
public import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Tactic.Ring

/-! # A paid complete cap loss at the common native observation stage -/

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
open Purelib.Roots
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Integration.Energy
open Purelib.Algebra.FiniteSum.Fin
open Primitive.Certificate (DensePrimitive)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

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

/-- Compute the signed primitive loss of the complete native cap at its fixed support.

The whole annulus charges each original coarse row once. Each original
inner face pays one support diagonal. The only span inputs are supplied
by that support, and the Lipschitz bound uses the supplied original polynomial.
-/
@[expose] public def capCornerLoss
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial) (support envelope : Box) :
    Fraction.Rational :=
  let slope := Bounds.Box.denseLipschitzBound polynomial envelope
  let diagonal := slope * support.diagonalSq
  let long := support.widthX + support.widthY
  let annular (row : Fin G.collar.count) :=
    let position := Fin.cast G.collar.count_eq row
    let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G position
    slope * short * long + diagonal
  sumFin annular + sumFin (fun _ : Fin (G.collar.count - 3 + 1) => diagonal)

set_option cleanup.letToHave false in
/-- The original stationary cap energy pays the computed loss at a common observation stage.

Every supplied fan request retains the exact original cap, row and clock
interval. The common stage pays all of them while the existing named
support gives the long span and the diagonal charge of the inner faces.
-/
public theorem cap_primitive_energy_lower_at_paid_stage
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
    show Prop from -capCornerLoss G primitive.value support envelope ≤ sumFin energy := by
  intro values energy
  let horizontal := support.widthX
  let vertical := support.widthY
  let long := horizontal + vertical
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
  exact cap_primitive_energy_lower_of_secants G cap bank (model := model) primitive strict supportGap refines
    requests sampleStage later long nonnegative diagonal

set_option cleanup.letToHave false in
/-- The original stationary cap energy pays the computed loss at the selected annular observation stage.

The common stage is read from the complete original secant bank. The
long span is the sum of the two side lengths of the named support,
whose squared diagonal pays the unchanged inner faces as well.
-/
public theorem cap_primitive_energy_lower_at_prepared_stage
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
    (refines : support.Refines envelope) (floor : Nat) :
    let paid := AnnularQuery.prepareFanSecantBank G cap floor
    let sampleStage := paid.2.val
    let values := cornerValuesAt G cap (model := model) primitive (queries G cap bank) sampleStage
    let energy (native : Fin cap.triangles.length) :=
      let ordered := values native
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (ordered 0))
        (Polygon.energyPrimitivePoint (ordered 1)) (Polygon.energyPrimitivePoint (ordered 2))
    show Prop from -capCornerLoss G primitive.value support envelope ≤ sumFin energy := by
  intro paid sampleStage values energy
  exact cap_primitive_energy_lower_at_paid_stage G cap bank (model := model) primitive strict supportGap refines
    (fun row fan => (paid.1.get row).1.get fan) sampleStage paid.2.property.2

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
