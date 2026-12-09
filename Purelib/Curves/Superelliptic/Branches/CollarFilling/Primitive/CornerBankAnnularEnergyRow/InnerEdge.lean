module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnularEnergy.Fan
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.FanClock
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnularEnergy.Second
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Polynomial
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.InnerEdge
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts
import Purelib.Tactic.Ring

/-! # Count-independent signed loss of the actual annular row -/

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

/-- Combine a fan lower bound and final-slot lower bound into the full `(n + 1)`-slot sum bound. -/
private theorem sumFin_split_lower {n : Nat} {energy : Fin (n + 1) → Fraction.Rational}
    {firstBound secondBound : Fraction.Rational}
    (fanLoss : -firstBound ≤ sumFin (fun fan : Fin n => energy fan.castSucc))
    (secondLoss : -secondBound ≤ energy (Fin.last n)) :
    -(firstBound + secondBound) ≤ sumFin energy := by
  have split : sumFin energy = sumFin (fun fan : Fin n => energy fan.castSucc) + energy (Fin.last n) := by
    have partition := sumFin_split (left := n) (right := 1) energy
    have fanValues : sumFin (fun fan : Fin n => energy (Fin.castAdd 1 fan)) =
        sumFin (fun fan : Fin n => energy fan.castSucc) :=
      sumFin_congr (fun _ => rfl)
    have lastValue : sumFin (fun slot : Fin 1 => energy (Fin.natAdd n slot)) = energy (Fin.last n) := by
      rewrite [sumFin_succ]
      change energy (Fin.last n) + (0 : Fraction.Rational) = energy (Fin.last n)
      ring1
    exact partition.trans (congrArg₂ (· + ·) fanValues lastValue)
  calc
    -(firstBound + secondBound) = -firstBound + -secondBound := by ring1
    _ ≤ sumFin (fun fan : Fin n => energy fan.castSucc) + energy (Fin.last n) :=
      Arithmetic.add_le_add_direct fanLoss secondLoss
    _ = sumFin energy := split.symm

set_option cleanup.letToHave false in
/-- Closed statement that the native annular row charges its outer fan and the original inner side. -/
@[expose] public def annular_row_polynomial_energy_lower_of_inner_edgeStatement : Prop :=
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
    ∀ (sampleStage : Nat) (long : Fraction.Rational),
      0 ≤ long → support.diagonalSq ≤ long ^ 2 →
      let position := Fin.cast G.collar.count_eq index
      let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G position
      let slope := Bounds.Box.denseLipschitzBound polynomial envelope
      let energy (slot : Fin (cap.interior + 2)) :=
        polynomialCornerEnergy G cap bank polynomial sampleStage (cap.annularIndex index slot)
      let entry := AnnularQuery.fanEntry G cap index
      let point (fan : Fin (cap.interior + 1)) (corner : Fin 3) :=
        chartParameter G cap (queries G cap bank (cap.annularIndex index fan.castSucc) corner) sampleStage
      (∀ fan, normSq (point fan 1 - point fan 0) ≤ (short * ((entry fan).right - (entry fan).left)) ^ 2) →
      show Prop from -(slope * short * long + slope * G.innerSecantScale * long) ≤ sumFin energy

set_option cleanup.letToHave false in
/-- The native annular row charges its outer fan and the original inner side.

The fan terms use the exact reversed child clock partition and the same
original corner table at the paid sample stage. The second strip face
uses the length of its retained inner edge.
-/
public theorem annular_row_polynomial_energy_lower_of_inner_edge :
    annular_row_polynomial_energy_lower_of_inner_edgeStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank index polynomial _support _envelope strict
    supportGap refines sampleStage long longNonnegative diagonal _position _short _slope _energy _entry _fanPoint
    shortSpans
  exact sumFin_split_lower
    (annular_fan_polynomial_energy_lower G cap bank index polynomial strict supportGap refines
      sampleStage long longNonnegative diagonal shortSpans)
    (second_corner_polynomial_energy_lower G cap bank index polynomial strict supportGap refines
      sampleStage long longNonnegative diagonal)

set_option cleanup.letToHave false in
/-- Closed statement that the primitive annular row charges its outer fan and the original inner side. -/
@[expose] public def annular_row_primitive_energy_lower_of_inner_edgeStatement : Prop :=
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
    ∀ (sampleStage : Nat) (long : Fraction.Rational),
      0 ≤ long → support.diagonalSq ≤ long ^ 2 →
      let position := Fin.cast G.collar.count_eq index
      let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G position
      let slope := Bounds.Box.denseLipschitzBound primitive.value envelope
      let values := cornerValuesAt G cap (model := model) primitive (queries G cap bank) sampleStage
      let energy (slot : Fin (cap.interior + 2)) :=
        let ordered := values (cap.annularIndex index slot)
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (ordered 0))
          (Polygon.energyPrimitivePoint (ordered 1)) (Polygon.energyPrimitivePoint (ordered 2))
      let entry := AnnularQuery.fanEntry G cap index
      let point (fan : Fin (cap.interior + 1)) (corner : Fin 3) :=
        chartParameter G cap (queries G cap bank (cap.annularIndex index fan.castSucc) corner) sampleStage
      (∀ fan, normSq (point fan 1 - point fan 0) ≤ (short * ((entry fan).right - (entry fan).left)) ^ 2) →
      show Prop from -(slope * short * long + slope * G.innerSecantScale * long) ≤ sumFin energy

set_option cleanup.letToHave false in
/-- The native annular row charges its outer fan and the original inner side.

The fan terms use the exact reversed child clock partition and the same
original corner table at the paid sample stage. The second strip face
uses the length of its retained inner edge.
-/
public theorem annular_row_primitive_energy_lower_of_inner_edge :
    annular_row_primitive_energy_lower_of_inner_edgeStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank index _coefficients _rows _centerStage model
    primitive _support _envelope strict supportGap refines sampleStage long longNonnegative diagonal _position _short
    _slope _values _energy _entry _fanPoint shortSpans
  have paid := annular_row_polynomial_energy_lower_of_inner_edge G cap bank index primitive.value
    strict supportGap refines sampleStage long longNonnegative diagonal shortSpans
  exact paid.trans_eq (sumFin_congr (fun slot =>
    primitiveCornerEnergy_eq G cap bank (model := model) primitive sampleStage (cap.annularIndex index slot))).symm

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
