module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnularEnergy.PaidEdges
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Polynomial
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.InnerEdge
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecant
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant.Total
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.Energy

/-! # Paid signed loss for the native annular row -/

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
open Purelib.Algebra.FiniteSum.Rational.Order
open Primitive.Certificate (DensePrimitive)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

open BoundaryCurve.Preparation.StripCoordinate

set_option cleanup.letToHave false in
/-- Closed statement that the native annular strip has polynomial signed loss paid by the packet scales. -/
@[expose] public def annular_polynomial_energy_lower_of_paid_edgesStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (bank : CornerBank G cap)
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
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
        let slope := Bounds.Box.denseLipschitzBound polynomial envelope
        let energy (row : Fin G.collar.count) (slot : Fin (cap.interior + 2)) :=
          polynomialCornerEnergy G cap bank polynomial sampleStage (cap.annularIndex row slot)
        let perimeter := sumFin (outerPacketScale cycle) +
          (cycle.edges.length : Fraction.Rational) * G.innerSecantCoefficient
        show Prop from -(slope * long * perimeter) ≤ sumFin (fun row => sumFin (energy row))

set_option cleanup.letToHave false in
/-- The native annular strip has a signed loss paid by the original packet scales.

The source packet counts cancel both edge scales. The second strip faces
use their actual inner endpoint samples, while the subdivided outer fans
include the complete original reversed child clocks.
-/
public theorem annular_polynomial_energy_lower_of_paid_edges :
    annular_polynomial_energy_lower_of_paid_edgesStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank polynomial _support _envelope strict
    supportGap refines requests sampleStage later long longNonnegative diagonal slope energy _perimeter
  let collar := G.collar
  let outer := fun position => outerSecantScale G position
  let charge (row : Fin collar.count) :=
    -(slope * outer (Fin.cast collar.count_eq row) * long + slope * G.innerSecantScale * long)
  have lower (row : Fin collar.count) : charge row ≤ sumFin (energy row) :=
    annular_row_polynomial_energy_lower_of_paid_edges G cap bank row polynomial strict supportGap
      refines (requests row) sampleStage (later row) long longNonnegative diagonal
  exact (sum_annular_edge_charges G slope long).symm.trans_le (IndexedBudget.sumFin_le lower)

set_option cleanup.letToHave false in
/-- Closed statement that the native annular strip has primitive signed loss paid by the packet scales. -/
@[expose] public def annular_primitive_energy_lower_of_paid_edgesStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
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
        let values := cornerValuesAt G cap (model := model) primitive (queries G cap bank) sampleStage
        let energy (row : Fin G.collar.count) (slot : Fin (cap.interior + 2)) :=
          let ordered := values (cap.annularIndex row slot)
          AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (ordered 0))
            (Polygon.energyPrimitivePoint (ordered 1)) (Polygon.energyPrimitivePoint (ordered 2))
        let perimeter := sumFin (outerPacketScale cycle) +
          (cycle.edges.length : Fraction.Rational) * G.innerSecantCoefficient
        show Prop from -(slope * long * perimeter) ≤ sumFin (fun row => sumFin (energy row))

set_option cleanup.letToHave false in
/-- The native annular strip has a signed loss paid by the original packet scales.

The source packet counts cancel both edge scales. The second strip faces
use their actual inner endpoint samples, while the subdivided outer fans
include the complete original reversed child clocks.
-/
public theorem annular_primitive_energy_lower_of_paid_edges :
    annular_primitive_energy_lower_of_paid_edgesStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank _coefficients _rows _centerStage model
    primitive _support _envelope strict supportGap refines requests sampleStage later long longNonnegative diagonal
    _slope _values _energy _perimeter
  have paid := annular_polynomial_energy_lower_of_paid_edges G cap bank primitive.value
    strict supportGap refines requests sampleStage later long longNonnegative diagonal
  exact paid.trans_eq (sumFin_congr (fun row => sumFin_congr fun slot =>
    primitiveCornerEnergy_eq G cap bank (model := model) primitive sampleStage (cap.annularIndex row slot))).symm

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
