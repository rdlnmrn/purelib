module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnularEnergy.FanCorner
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.FanClock
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Polynomial
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Clocks
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Tactic.Ring

/-! # Signed fan loss on the original annular clock -/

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

/-- Negating a product moves the sign onto the left factor. -/
private theorem neg_mul_eq_neg_mul_left (a b : Fraction.Rational) : -(a * b) = (-a) * b := by
  ring1

set_option cleanup.letToHave false in
/-- Closed statement that the original annular fan sums the signed polynomial loss on its bounded child clocks. -/
@[expose] public def annular_fan_polynomial_energy_lower_of_spansStatement : Prop :=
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
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    {support envelope : Box}, overlaps.cap.box.StrictInterior support →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support →
    support.Refines envelope →
    ∀ (sampleStage : Nat) (long : Fraction.Rational), 0 ≤ long →
    let position := Fin.cast G.collar.count_eq index
    let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G position
    let slope := Bounds.Box.denseLipschitzBound polynomial envelope
    let energy (slot : Fin (cap.interior + 2)) :=
      polynomialCornerEnergy G cap bank polynomial sampleStage (cap.annularIndex index slot)
    let entry := AnnularQuery.fanEntry G cap index
    let point (fan : Fin (cap.interior + 1)) (corner : Fin 3) :=
      chartParameter G cap (queries G cap bank (cap.annularIndex index fan.castSucc) corner) sampleStage
    (∀ fan, normSq (point fan 1 - point fan 0) ≤ (short * ((entry fan).right - (entry fan).left)) ^ 2) →
    (∀ fan, normSq (point fan 2 - point fan 0) ≤ long ^ 2) →
    show Prop from -(slope * short * long) ≤
      sumFin (fun fan : Fin (cap.interior + 1) => energy fan.castSucc)

set_option cleanup.letToHave false in
/-- The original annular fan sums the signed loss on its bounded child clocks.

The fan terms use the exact reversed child clock partition and the same
original corner table at the paid sample stage.
-/
public theorem annular_fan_polynomial_energy_lower_of_spans :
    annular_fan_polynomial_energy_lower_of_spansStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank index polynomial _support _envelope strict
    supportGap refines sampleStage long longNonnegative _position short slope energy entry _fanPoint shortSpans
    longSpans
  let budget := slope * short * long
  let gap (fan : Fin (cap.interior + 1)) := (entry fan).right - (entry fan).left
  have gaps : sumFin gap = 1 :=
    let polygon := G.polygon
    let collar := G.collar
    let subdivision := cap.subdivisionTail
    BoundaryCurve.OuterSubdivision.reversed_gaps_sum polygon collar.count collar.count_eq cap.interior
      cap.stages.interior.property subdivision.indexed.val subdivision.indexed.property index
  have weighted : sumFin (fun fan => -(budget * gap fan)) = -budget := by
    calc
      _ = sumFin (fun fan => (-budget) * gap fan) := sumFin_congr (fun fan => neg_mul_eq_neg_mul_left budget (gap fan))
      _ = (-budget) * sumFin gap := sumFin_mul_left _ _
      _ = -budget := (congrArg (fun total => (-budget) * total) gaps).trans (Fraction.Field.mul_one_direct _)
  have pointwise (fan : Fin (cap.interior + 1)) : -(budget * gap fan) ≤ energy fan.castSucc :=
    fan_corner_polynomial_energy_lower_of_spans G cap bank index fan polynomial strict supportGap refines
      sampleStage long longNonnegative (shortSpans fan) (longSpans fan)
  exact weighted.symm.trans_le (IndexedBudget.sumFin_le pointwise)

set_option cleanup.letToHave false in
/-- Closed statement that the original annular fan sums the signed primitive loss on its bounded child clocks. -/
@[expose] public def annular_fan_primitive_energy_lower_of_spansStatement : Prop :=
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
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {centerStage : Nat} {model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    {support envelope : Box}, overlaps.cap.box.StrictInterior support →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support →
    support.Refines envelope →
    ∀ (sampleStage : Nat) (long : Fraction.Rational), 0 ≤ long →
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
    (∀ fan, normSq (point fan 2 - point fan 0) ≤ long ^ 2) →
    show Prop from -(slope * short * long) ≤
      sumFin (fun fan : Fin (cap.interior + 1) => energy fan.castSucc)

set_option cleanup.letToHave false in
/-- The original annular fan sums the signed loss on its bounded child clocks.

The fan terms use the exact reversed child clock partition and the same
original corner table at the paid sample stage.
-/
public theorem annular_fan_primitive_energy_lower_of_spans :
    annular_fan_primitive_energy_lower_of_spansStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank index _coefficients _rows _centerStage model
    primitive _support _envelope strict supportGap refines sampleStage long longNonnegative _position _short _slope
    _values _energy _entry _fanPoint shortSpans longSpans
  have paid := annular_fan_polynomial_energy_lower_of_spans G cap bank index primitive.value
    strict supportGap refines sampleStage long longNonnegative shortSpans longSpans
  exact paid.trans_eq (sumFin_congr (fun fan =>
    primitiveCornerEnergy_eq G cap bank (model := model) primitive sampleStage (cap.annularIndex index
      fan.castSucc))).symm

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
