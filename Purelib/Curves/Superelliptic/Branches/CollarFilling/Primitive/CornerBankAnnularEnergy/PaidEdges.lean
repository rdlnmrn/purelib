module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnularEnergyRow.InnerEdge
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Polynomial
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.InnerEdge
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnular.Secant
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecant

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
open Primitive.Certificate (DensePrimitive)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

set_option cleanup.letToHave false in
/-- Closed statement that the paid original secants bound the polynomial signed energy of the annular row. -/
@[expose] public def annular_row_polynomial_energy_lower_of_paid_edgesStatement : Prop :=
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
    (bank : CornerBank G cap) (index : Fin G.collar.count)
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    {support envelope : Box},
    overlaps.cap.box.StrictInterior support →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support →
    support.Refines envelope →
    ∀ (requests : (fan : Fin (cap.interior + 1)) → AnnularQuery.FanSecantRequest G cap index fan)
      (sampleStage : Nat),
      (∀ fan, (requests fan).stage ≤ sampleStage) →
      ∀ (long : Fraction.Rational),
        0 ≤ long → support.diagonalSq ≤ long ^ 2 →
        let position := Fin.cast G.collar.count_eq index
        let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G position
        let slope := Bounds.Box.denseLipschitzBound polynomial envelope
        let energy (slot : Fin (cap.interior + 2)) :=
          polynomialCornerEnergy G cap bank polynomial sampleStage (cap.annularIndex index slot)
        show Prop from -(slope * short * long + slope * G.innerSecantScale * long) ≤ sumFin energy

set_option cleanup.letToHave false in
/-- The paid original secants bound the complete signed energy of the original annular row.

Every stationary corner is evaluated at the supplied common stage. The
estimate charges its two outer readings according to their own retained
child clock gap and sums those weights in the original row order.
-/
public theorem annular_row_polynomial_energy_lower_of_paid_edges :
    annular_row_polynomial_energy_lower_of_paid_edgesStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank index polynomial _support _envelope strict
    supportGap refines requests sampleStage later long longNonnegative diagonal _position _short _slope _energy
  exact annular_row_polynomial_energy_lower_of_inner_edge G cap bank index polynomial strict supportGap refines
    sampleStage long longNonnegative diagonal
    (fun fan => fan_corner_secant_normSq G cap bank index fan (requests fan) sampleStage (later fan))

set_option cleanup.letToHave false in
/-- Closed statement that the paid original secants bound the primitive signed energy of the annular row. -/
@[expose] public def annular_row_primitive_energy_lower_of_paid_edgesStatement : Prop :=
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
    (bank : CornerBank G cap) (index : Fin G.collar.count)
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {centerStage : Nat} {model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    {support envelope : Box},
    overlaps.cap.box.StrictInterior support →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support →
    support.Refines envelope →
    ∀ (requests : (fan : Fin (cap.interior + 1)) → AnnularQuery.FanSecantRequest G cap index fan)
      (sampleStage : Nat),
      (∀ fan, (requests fan).stage ≤ sampleStage) →
      ∀ (long : Fraction.Rational),
        0 ≤ long → support.diagonalSq ≤ long ^ 2 →
        let position := Fin.cast G.collar.count_eq index
        let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G position
        let slope := Bounds.Box.denseLipschitzBound primitive.value envelope
        let values := cornerValuesAt G cap (model := model) primitive (queries G cap bank) sampleStage
        let energy (slot : Fin (cap.interior + 2)) :=
          let ordered := values (cap.annularIndex index slot)
          AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (ordered 0))
            (Polygon.energyPrimitivePoint (ordered 1)) (Polygon.energyPrimitivePoint (ordered 2))
        show Prop from -(slope * short * long + slope * G.innerSecantScale * long) ≤ sumFin energy

set_option cleanup.letToHave false in
/-- The paid original secants bound the complete signed energy of the original annular row.

Every stationary corner is evaluated at the supplied common stage. The
estimate charges its two outer readings according to their own retained
child clock gap and sums those weights in the original row order.
-/
public theorem annular_row_primitive_energy_lower_of_paid_edges :
    annular_row_primitive_energy_lower_of_paid_edgesStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank index _coefficients _rows _centerStage model
    primitive _support _envelope strict supportGap refines requests sampleStage later long longNonnegative diagonal
    _position _short _slope _values _energy
  have paid := annular_row_polynomial_energy_lower_of_paid_edges G cap bank index primitive.value
    strict supportGap refines requests sampleStage later long longNonnegative diagonal
  exact paid.trans_eq (sumFin_congr (fun slot =>
    primitiveCornerEnergy_eq G cap bank (model := model) primitive sampleStage (cap.annularIndex index slot))).symm

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
