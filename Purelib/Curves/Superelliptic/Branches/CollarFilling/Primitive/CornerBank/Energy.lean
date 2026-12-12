module
public import Purelib.Integration.Energy.AffineTriangle

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnularEnergy.Paid
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecant
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Sum
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Support
import Purelib.Integration.Energy.AffineTriangle.PrimitiveBox
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Tactic.Ring

/-! # Signed energy of the complete original cap face table -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Integration.Energy
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order
open Primitive.Certificate (DensePrimitive)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

/-- Negating a sum of two rationals distributes across its summands. -/
private theorem neg_add_eq (left right : Fraction.Rational) : -(left + right) = -left + -right := by
  ring1

/-- Bound one inner primitive triangle's signed energy from corner readbacks inside a support refining the envelope. -/
private theorem inner_triangle_energy_lower (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (support envelope : Box) (refines : support.Refines envelope)
    (v0 v1 v2 p0 p1 p2 : Canonical)
    (h0 : support.Contains p0) (h1 : support.Contains p1) (h2 : support.Contains p2)
    (r0 : v0 = polynomial.eval p0) (r1 : v1 = polynomial.eval p1) (r2 : v2 = polynomial.eval p2) :
    -(Bounds.Box.denseLipschitzBound polynomial envelope * support.diagonalSq) ≤
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint v0)
        (Polygon.energyPrimitivePoint v1) (Polygon.energyPrimitivePoint v2) := by
  rewrite [r0, r1, r2]
  exact AffineTriangle.polynomial_energy_lower_of_span polynomial envelope
    (refines.contains h0) (refines.contains h1) (refines.contains h2)
    (support.normSq_sub_le_diagonalSq h1 h0)
    (support.normSq_sub_le_diagonalSq h2 h0)

set_option cleanup.letToHave false in
/-- Closed statement that the exact paid annular and inner-filling losses bound all original native cap faces. -/
@[expose] public def cap_primitive_energy_lower_of_secantsStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
    {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
    {requested : Fraction.Rational} {square : Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (bank : CornerBank G cap)
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {centerStage : Nat} {model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    {support envelope : Box},
    overlaps.cap.box.StrictInterior support →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support →
    support.Refines envelope →
    ∀ (requests : (row : Fin G.collar.count) → (fan : Fin (cap.interior + 1)) →
        AnnularQuery.FanSecantRequest G cap row fan)
      (sampleStage : Nat),
      (∀ row fan, (requests row fan).stage ≤ sampleStage) →
      ∀ (long : Fraction.Rational),
        0 ≤ long → support.diagonalSq ≤ long ^ 2 →
        let slope := Bounds.Box.denseLipschitzBound primitive.value envelope
        let annularLoss (row : Fin G.collar.count) :=
          let position := Fin.cast G.collar.count_eq row
          let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G position
          slope * short * long + slope * support.diagonalSq
        let innerLoss (_face : Fin (G.collar.count - 3 + 1)) :=
          slope * support.diagonalSq
        let values := cornerValuesAt G cap (model := model) primitive (queries G cap bank) sampleStage
        let energy (native : Fin cap.triangles.length) :=
          let ordered := values native
          AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (ordered 0))
            (Polygon.energyPrimitivePoint (ordered 1)) (Polygon.energyPrimitivePoint (ordered 2))
        show Prop from -(sumFin annularLoss + sumFin innerLoss) ≤ sumFin energy

set_option cleanup.letToHave false in
/-- The exact paid annular losses and the inner-filling loss bound all original native faces of the cap.

Each annular row pays one bound with no fan-count multiplier. The
unchanged inner-filling faces pay their named support diagonal. The
sum uses the same stationary corner table and native face order.
-/
public theorem cap_primitive_energy_lower_of_secants :
    cap_primitive_energy_lower_of_secantsStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank _coefficients _rows _centerStage model
    primitive support envelope strict supportGap refines requests sampleStage later long longNonnegative diagonal
    _slope annularLoss innerLoss values energy
  let annular (row : Fin G.collar.count) :=
    sumFin (fun slot : Fin (cap.interior + 2) => energy (cap.annularIndex row slot))
  let inner (face : Fin (G.collar.count - 3 + 1)) := energy (cap.innerFaceIndex face)
  have rowPaid (row : Fin G.collar.count) : -annularLoss row ≤ annular row :=
    annular_row_primitive_energy_lower_of_secants G cap bank row (model := model)
      primitive strict supportGap refines (requests row) sampleStage (later row) long longNonnegative diagonal
  have innerPaid (face : Fin (G.collar.count - 3 + 1)) :
      -innerLoss face ≤ inner face := by
    let native := cap.innerFaceIndex face
    let point := fun corner => chartParameter G cap (queries G cap bank native corner) sampleStage
    have contained (corner : Fin 3) : support.Contains (point corner) :=
      chartParameter_inside_support G cap (queries G cap bank native corner) strict supportGap sampleStage
    have read (corner : Fin 3) : values native corner = primitive.value.eval (point corner) :=
      cornerValuesAt_get G cap (model := model) primitive (queries G cap bank) sampleStage native corner
    exact inner_triangle_energy_lower primitive.value support envelope refines
      (values native 0) (values native 1) (values native 2) (point 0) (point 1) (point 2)
      (contained 0) (contained 1) (contained 2) (read 0) (read 1) (read 2)
  have paidOuter : -sumFin annularLoss ≤ sumFin annular :=
    (sumFin_neg annularLoss).symm.le.trans (IndexedBudget.sumFin_le rowPaid)
  have paidInner : -sumFin innerLoss ≤ sumFin inner :=
    (sumFin_neg innerLoss).symm.le.trans (IndexedBudget.sumFin_le innerPaid)
  calc
    _ = -sumFin annularLoss + -sumFin innerLoss := neg_add_eq (sumFin annularLoss) (sumFin innerLoss)
    _ ≤ sumFin annular + sumFin inner := Arithmetic.add_le_add_direct paidOuter paidInner
    _ = _ := (cap.sumFin_faces energy).symm

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
