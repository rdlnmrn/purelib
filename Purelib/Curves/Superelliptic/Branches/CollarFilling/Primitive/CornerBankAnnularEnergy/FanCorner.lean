module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.Annular
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Support
import Purelib.Integration.Energy.AffineTriangle.PrimitiveBox
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.FanClock
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
import Purelib.Tactic.Ring
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Polynomial

/-! # The signed short-side loss of a retained annular fan face -/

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
open Primitive.Certificate (DensePrimitive)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

/-- Regroup the negated scalar product for a short-side fan span bound. -/
private theorem neg_mul_assoc_fan (slope short long gap : Fraction.Rational) :
    -((slope * short * long) * gap) = -(slope * (short * gap) * long) := by
  ring1

set_option cleanup.letToHave false in
/-- Closed statement that a stationary fan triangle loses at most its assigned share of the original row bound. -/
@[expose] public def fan_corner_polynomial_energy_lower_of_spansStatement : Prop :=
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
    (bank : CornerBank G cap) (index : Fin G.collar.count)
    (fan : Fin (cap.interior + 1))
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    {support envelope : Box},
    overlaps.cap.box.StrictInterior support →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support →
    support.Refines envelope →
    ∀ (sampleStage : Nat) (long : Fraction.Rational),
      0 ≤ long →
      let entry := AnnularQuery.fanEntry G cap index fan
      let position := Fin.cast G.collar.count_eq index
      let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G position
      let slope := Bounds.Box.denseLipschitzBound polynomial envelope
      let native := cap.annularIndex index fan.castSucc
      let point := fun corner => chartParameter G cap (queries G cap bank native corner) sampleStage
      normSq (point 1 - point 0) ≤ (short * (entry.right - entry.left)) ^ 2 →
      normSq (point 2 - point 0) ≤ long ^ 2 →
      -((slope * short * long) * (entry.right - entry.left)) ≤
        polynomialCornerEnergy G cap bank polynomial sampleStage native

set_option cleanup.letToHave false in
/-- The actual stationary primitive triangle loses at most its assigned share of the original row bound.

The first two original corners retain their paid outer secant. The third
corner is the long side's other endpoint inside the named support.
The loss is proportional to the short side's exact original clock gap.
-/
public theorem fan_corner_polynomial_energy_lower_of_spans :
    fan_corner_polynomial_energy_lower_of_spansStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank _index _fan polynomial support envelope
    strict supportGap refines sampleStage long longNonnegative entry position short slope native point shortSpan
    longSpan
  have inSupport (corner : Fin 3) : support.Contains (point corner) :=
    chartParameter_inside_support G cap (queries G cap bank native corner) strict supportGap sampleStage
  have contained (corner : Fin 3) := refines.contains (inSupport corner)
  have gapNonnegative : 0 ≤ entry.right - entry.left := Arithmetic.sub_nonneg_direct entry.bounds.2.2.1.le
  have shortNonnegative : 0 ≤ short * (entry.right - entry.left) :=
    Arithmetic.mul_nonneg_direct
      (BoundaryCurve.Preparation.StripCoordinate.outerSecantScale_positive G position).le gapNonnegative
  have energy := AffineTriangle.polynomial_energy_lower_of_squared_spans polynomial envelope
    (contained 0) (contained 1) (contained 2) shortNonnegative longNonnegative shortSpan longSpan
  change _ ≤ polynomialCornerEnergy G cap bank polynomial sampleStage native
  exact (neg_mul_assoc_fan slope short long (entry.right - entry.left)).trans_le energy

set_option cleanup.letToHave false in
/-- Closed statement that a stationary primitive fan triangle loses at most its assigned share of the row bound. -/
@[expose] public def fan_corner_primitive_energy_lower_of_spansStatement : Prop :=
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
    (bank : CornerBank G cap) (index : Fin G.collar.count)
    (fan : Fin (cap.interior + 1))
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {centerStage : Nat} {model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    {support envelope : Box},
    overlaps.cap.box.StrictInterior support →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support →
    support.Refines envelope →
    ∀ (sampleStage : Nat) (long : Fraction.Rational),
      0 ≤ long →
      let entry := AnnularQuery.fanEntry G cap index fan
      let position := Fin.cast G.collar.count_eq index
      let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G position
      let slope := Bounds.Box.denseLipschitzBound primitive.value envelope
      let native := cap.annularIndex index fan.castSucc
      let point := fun corner => chartParameter G cap (queries G cap bank native corner) sampleStage
      let values := cornerValuesAt G cap (model := model) primitive (queries G cap bank) sampleStage native
      normSq (point 1 - point 0) ≤ (short * (entry.right - entry.left)) ^ 2 →
      normSq (point 2 - point 0) ≤ long ^ 2 →
      -((slope * short * long) * (entry.right - entry.left)) ≤
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
          (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2))

set_option cleanup.letToHave false in
/-- The actual stationary primitive triangle loses at most its assigned share of the original row bound.

The first two original corners retain their paid outer secant. The third
corner is the long side's other endpoint inside the named support.
The loss is proportional to the short side's exact original clock gap.
-/
public theorem fan_corner_primitive_energy_lower_of_spans :
    fan_corner_primitive_energy_lower_of_spansStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank index fan _coefficients _rows _centerStage
    model primitive _support _envelope strict supportGap refines sampleStage long longNonnegative _entry _position
    _short _slope native _point _values shortSpan longSpan
  have paid := fan_corner_polynomial_energy_lower_of_spans G cap bank index fan primitive.value
    strict supportGap refines sampleStage long longNonnegative shortSpan longSpan
  exact paid.trans_eq (primitiveCornerEnergy_eq G cap bank (model := model) primitive sampleStage native).symm

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
