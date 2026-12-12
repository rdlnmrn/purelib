module
public import Purelib.Integration.Energy.AffineTriangle

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnularEnergyFan.Spans
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnularEnergySecond.Spans
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.InnerEdge
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnular.MixedSpan
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.MixedSpan
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnular.Secant
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecant
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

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

/-- Add zero on the right of a rational number. -/
private theorem add_zero_rat (x : Fraction.Rational) : x + 0 = x := by
  ring1

/-- Distribute unary negation over a rational sum. -/
private theorem neg_add_rat (a b : Fraction.Rational) : -(a + b) = -a + -b := by
  ring1

set_option cleanup.letToHave false in
/-- Closed statement that one original annular row pays both short sides using its actual local mixed span. -/
@[expose] public def annular_row_primitive_energy_lower_of_mixed_spanStatement : Prop :=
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
    ∀ (requests : (fan : Fin (cap.interior + 1)) → AnnularQuery.FanSecantRequest G cap index fan)
      (sampleStage : Nat), (∀ fan, (requests fan).stage ≤ sampleStage) →
    let position := Fin.cast G.collar.count_eq index
    let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G position
    let long := G.mixedSecantScale
    let slope := Bounds.Box.denseLipschitzBound primitive.value envelope
    let values := cornerValuesAt G cap (model := model) primitive (queries G cap bank) sampleStage
    let energy (slot : Fin (cap.interior + 2)) :=
      let ordered := values (cap.annularIndex index slot)
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (ordered 0))
        (Polygon.energyPrimitivePoint (ordered 1)) (Polygon.energyPrimitivePoint (ordered 2))
    show Prop from -(slope * short * long + slope * G.innerSecantScale * long) ≤ sumFin energy

set_option cleanup.letToHave false in
/-- One original annular row pays both short sides using its actual local mixed span.

Every outer sector uses its retained secant request and original reversed
child clock. The second triangle uses the same local span of that row
and its original inner side.
-/
public theorem annular_row_primitive_energy_lower_of_mixed_span :
    annular_row_primitive_energy_lower_of_mixed_spanStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank index _coefficients _rows _centerStage model
    primitive _support _envelope strict supportGap refines requests sampleStage later _position short long slope
    _values energy
  let budget := slope * short * long
  let first : Fin (cap.interior + 1) := ⟨0, Nat.zero_lt_succ _⟩
  have stagePaid : G.retainedPath.sampling.stage ≤ sampleStage :=
    (requests first).lower.trans (later first)
  have longNonnegative : 0 ≤ long := G.mixedSecantScale_nonnegative
  have fanLoss : -budget ≤ sumFin (fun fan : Fin (cap.interior + 1) => energy fan.castSucc) :=
    annular_fan_primitive_energy_lower_of_spans G cap bank index (model := model) primitive strict supportGap
      refines sampleStage long longNonnegative
      (fun fan => fan_corner_secant_normSq G cap bank index fan (requests fan) sampleStage (later fan))
      (fun fan => fan_corner_mixed_normSq G cap bank index fan sampleStage stagePaid)
  let final := Fin.last (cap.interior + 1)
  have secondLoss : -(slope * G.innerSecantScale * long) ≤ energy final :=
    second_corner_primitive_energy_lower_of_spans G cap bank index (model := model) primitive strict supportGap
      refines sampleStage long longNonnegative (second_corner_mixed_normSq G cap bank index sampleStage stagePaid)
  have split : sumFin energy = sumFin (fun fan : Fin (cap.interior + 1) => energy fan.castSucc) + energy final := by
    have partition := sumFin_split (left := cap.interior + 1) (right := 1) energy
    have fanValues : sumFin (fun fan : Fin (cap.interior + 1) => energy (Fin.castAdd 1 fan)) =
        sumFin (fun fan : Fin (cap.interior + 1) => energy fan.castSucc) :=
      sumFin_congr (fun _ => rfl)
    have lastValue : sumFin (fun slot : Fin 1 => energy (Fin.natAdd (cap.interior + 1) slot)) = energy final := by
      rewrite [sumFin_succ]
      exact add_zero_rat (energy final)
    exact partition.trans (congrArg₂ (· + ·) fanValues lastValue)
  calc
    _ = -budget + -(slope * G.innerSecantScale * long) := neg_add_rat budget (slope * G.innerSecantScale * long)
    _ ≤ _ := Arithmetic.add_le_add_direct fanLoss secondLoss
    _ = _ := split.symm

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
